import XuGraph.Chapter07.CayleyDoubleCoset
import XuGraph.Chapter07.CayleyLabels

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

variable {F L : Subgroup G} [F.Normal]

structure Coordinates (F L : Subgroup G) [F.Normal] (A : Type*) [Group A] where
  lift : A → G
  unit : lift 1 = 1
  separate : ∀ i j, (lift i)⁻¹ * lift j ∈ L → i = j
  cover : ∀ g, ∃ i, (lift i)⁻¹ * g ∈ L
  diff : ∀ i j, (((lift i)⁻¹ * lift j : G) : G ⧸ F) = lift (i⁻¹ * j)

theorem coordinates [Finite G] [Fact p.Prime] (l : F ≤ L) (sz : F.index = p^2)
    (c : ¬ IsCyclic (G ⧸ F)) :
    ∃ (A : Type v) (_ : Group A), Nonempty (Coordinates F L A) := by
  let q := QuotientGroup.mk' F
  have card : Nat.card (G ⧸ F) = p^2 := F.index_eq_card.symm.trans sz
  let grp : Group (G ⧸ F) := inferInstance
  letI : CommGroup (G ⧸ F) := { grp with
    mul_comm := IsPGroup.commutative_of_card_eq_prime_sq card }
  obtain ⟨K,d,u⟩ := complement card c (L.map q)
  let s : K → G := fun i => if i = 1 then 1 else i.val.out
  have split (i : K) : q (s i) = i.val := by
    by_cases a : i = 1
    · simp [s,a]
    rw [show s i = _ from if_neg a]
    exact QuotientGroup.out_eq' _
  refine ⟨K,_,⟨⟨s,by simp [s],?_,?_,?_⟩⟩⟩
  · intro i j h
    have a : i.val⁻¹ * j.val ∈ L.map q :=
      ⟨_,h,by rw [map_mul,map_inv,split,split]⟩
    exact Subtype.ext (inv_mul_eq_one.mp (disjoint_def.mp d
      (K.mul_mem (K.inv_mem i.property) j.property) a))
  · intro g
    obtain ⟨i,hi,y,⟨v,hv,rfl⟩,e⟩ := mem_sup_of_normal_right.mp
      (show q g ∈ K ⊔ L.map q by rw [u];trivial)
    let k : K := ⟨i,hi⟩
    have r : q (s k * v) = q g := by rw [map_mul,split];exact e
    have t := l (QuotientGroup.eq.mp (show ((s k * v : G) : G ⧸ F) = g from r))
    rw [mul_inv_rev,mul_assoc,L.mul_mem_cancel_left (L.inv_mem hv)] at t
    exact ⟨k,t⟩
  · intro i j
    change q ((s i)⁻¹ * s j) = q (s (i⁻¹ * j))
    rw [map_mul,map_inv,split,split,split]
    rfl

namespace Coordinates
variable {A : Type*} [Group A] (c : Coordinates F L A)

def word (t : A × L) : G := c.lift t.1 * t.2

theorem word_one : c.word 1 = 1 := by change c.lift 1 * 1 = 1;rw [c.unit,mul_one]

theorem surjective : Function.Surjective c.word := by
  intro g
  obtain ⟨i,h⟩ := c.cover g
  exact ⟨(i,⟨_,h⟩),mul_inv_cancel_left _ _⟩

theorem reduce (t u : A × L) (e : (c.word t)⁻¹ * c.word u ∈ L) : t.1 = u.1 := by
  rw [word,word,mul_inv_rev,mul_assoc, L.mul_mem_cancel_left (L.inv_mem t.2.property),
    ← mul_assoc,L.mul_mem_cancel_right u.2.property] at e
  exact c.separate _ _ e

theorem inside (t u : A × L) (e : t.1 = u.1) :
    (c.word t)⁻¹ * c.word u = t.2.val⁻¹ * u.2.val := by
  rw [word,word,e,mul_inv_rev,mul_assoc,inv_mul_cancel_left]

theorem outside (r : ∀ a b : G ⧸ F, a*b=b*a) (t u : A × L) :
    (((c.word t)⁻¹ * c.word u : G) : G ⧸ F) = c.word (t⁻¹ * u) := by
  change (((c.lift t.1 * t.2.val)⁻¹ * (c.lift u.1 * u.2.val) : G) : G ⧸ F) =
    ((c.lift (t.1⁻¹ * u.1) * (t.2.val⁻¹ * u.2.val) : G) : G ⧸ F)
  rw [mul_inv_rev,mul_assoc,← mul_assoc (c.lift t.1)⁻¹,QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, c.diff, r, QuotientGroup.mk_mul F (c.lift _),
    QuotientGroup.mk_mul F (t.2.val)⁻¹,mul_assoc,r (u.2.val : G ⧸ F)]

end Coordinates

end Cayley.Small

end
end Xu
