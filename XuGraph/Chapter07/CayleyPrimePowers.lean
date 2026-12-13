import XuGraph.Chapter07.CayleySection

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type u} [Group G] {p d : ℕ} {R : V → V → Prop}

variable [Finite G] [Fact p.Prime] [MulAction G V] {x : V}

theorem split_model {F : Subgroup G} [F.Normal] {A : Type u} [Group A]
    (c : Coordinates F (normalizer (stabilizer G x : Set G)) A)
    (h : stabilizer G x ≤ F) (n : F ≤ normalizer (stabilizer G x : Set G))
    (j : (stabilizer G x).relIndex F = p) (sz : F.index = p^2)
    (t : Full G x) (a : Invariant G R) (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) :
    HasModel R := by
  let H := stabilizer G x
  let L := normalizer (H : Set G)
  have hl : H ≤ L := le_normalizer
  haveI := (normal_subgroupOf_iff_le_normalizer hl).mpr (le_refl L)
  let f (i : A × L) := c.word i • x
  refine quotient_model f ((⊥ : Subgroup A).prod (H.subgroupOf L)) ?_ ?_ ?_ l e
  · intro y
    obtain ⟨g,rfl⟩ := t y
    obtain ⟨w,rfl⟩ := c.surjective g
    exact ⟨w,rfl⟩
  · intro i k
    change c.word i • x = c.word k • x ↔
      i.1⁻¹ * k.1 = 1 ∧ i.2.val⁻¹ * k.2.val ∈ H
    rw [same_image,inv_mul_eq_one]
    constructor
    · intro b
      have r := c.reduce i k (hl b)
      exact ⟨r,(c.inside i k r) ▸ b⟩
    rintro ⟨r,b⟩
    rwa [c.inside i k r]
  · intro i k
    change R (c.word i • x) (c.word k • x) ↔ R (c.word 1 • x) (c.word (i⁻¹ * k) • x)
    rw [c.word_one,one_smul,shift a x (c.word i) (c.word k)]
    by_cases r : i.1 = k.1
    · rw [c.inside i k r]
      change _ ↔ R x ((c.lift (i.1⁻¹ * k.1) * (i.2.val⁻¹ * k.2.val)) • x)
      rw [r,inv_mul_cancel,c.unit,one_mul]
    have comm := IsPGroup.commutative_of_card_eq_prime_sq (F.index_eq_card.symm.trans sz)
    exact across a h n j (fun b => r (c.reduce i k b)) (c.outside comm i k)

theorem minimal_model (g : IsPGroup p G) (t : Full G x) (m : Minimal G x)
    (sz : Nat.card V = p ^ d) (b : d ≤ 3)
    (a : Invariant G R) (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  by_cases r : (stabilizer G x).Normal
  · exact normal_model t r a l e
  have h := overgroups g t m
  obtain ⟨i,j,z⟩ := index_alternative h (t.index.trans sz) b r
  have n := (normal_subgroupOf_iff_le_normalizer h).mp
    (normal_index (g.to_subgroup _) (H := (stabilizer G x).subgroupOf (frattini G)) j)
  obtain ⟨A,ga,⟨c⟩⟩ := coordinates n i z
  exact split_model c h n j i t a l e

theorem prime_representation [Finite V] (t : PointTransitive R)
    (sz : Nat.card V = p ^ d) (b : d ≤ 3)
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  let x := e.choose
  have f : Full (relGroup R) x := t x
  let P : Sylow p (relGroup R) := Classical.arbitrary _
  obtain ⟨K,h,m⟩ := (f.sylow_full P sz).minimal
  exact minimal_model (P.isPGroup'.to_subgroup K) h m sz b
    (fun g => g.val.val.property) l e

end Cayley.Small

end
end Xu
