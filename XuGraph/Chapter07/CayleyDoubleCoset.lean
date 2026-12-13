import XuGraph.Chapter07.CayleyComplement

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

variable {H F : Subgroup G}

theorem escapes [Finite G] {g : G} (a : g ∉ normalizer (H : Set G)) :
    ∃ h ∈ H, g⁻¹ * h * g ∉ H := by
  by_contra! t
  let c := MulAut.conj g⁻¹
  have e (b) : c b = g⁻¹ * b * g := by simp [c]
  let f : H → H := fun b => ⟨c b,by rw [e]; exact t _ b.property⟩
  have onto := Finite.surjective_of_injective (show Function.Injective f from
    fun _ _ i => Subtype.ext (c.injective (congrArg Subtype.val i)))
  apply a
  refine mem_normalizer_iff''.mpr fun y => ⟨t y, fun hy => ?_⟩
  rw [← e] at hy
  obtain ⟨b,hb⟩ := onto ⟨c y,hy⟩
  exact (show b.val = y from c.injective (congrArg Subtype.val hb)) ▸ b.property

theorem coset_product [Finite G] [Fact p.Prime] [nF : F.Normal]
    (h : H ≤ F) (l : F ≤ normalizer (H : Set G)) (i : H.relIndex F = p)
    {g u : G} (a : g ∉ normalizer (H : Set G)) (b : (g : G ⧸ F) = u) :
    ∃ s ∈ H, ∃ t ∈ H, u = s * g * t := by
  haveI := (normal_subgroupOf_iff_le_normalizer h).mpr l
  let q := QuotientGroup.mk' (H.subgroupOf F)
  let f : H →* F :=
    { toFun := fun x => ⟨g⁻¹ * x.val * g,nF.conj_mem' _ (h x.property) g⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp [mul_assoc]) }
  obtain ⟨s,hs,ne⟩ := escapes a
  have sz : Nat.card (F ⧸ H.subgroupOf F) = p :=
    (H.subgroupOf F).index_eq_card.symm.trans i
  have ng : q (f ⟨s,hs⟩) ≠ 1 := fun k => ne (mem_subgroupOf.mp
    ((QuotientGroup.eq_one_iff (N := H.subgroupOf F) (f ⟨s,hs⟩)).mp k))
  have all := zpowers_eq_top_of_prime_card sz ng
  let v : F := ⟨_,QuotientGroup.eq.mp b⟩
  obtain ⟨k,ek⟩ := (mem_zpowers_iff.mp (show q v ∈ zpowers (q (f ⟨s,hs⟩)) by rw [all];trivial))
  rw [← map_zpow,← map_zpow] at ek
  let w : H := (⟨s,hs⟩ : H)^k
  have m : (f w)⁻¹ * v ∈ H.subgroupOf F := QuotientGroup.eq.mp ek
  refine ⟨w,w.property,_,mem_subgroupOf.mp m,?_⟩
  change u = w.val * g * ((g⁻¹ * w.val * g)⁻¹ * (g⁻¹ * u))
  group

theorem across [Finite G] [Fact p.Prime] [F.Normal] [MulAction G V]
    {x : V} (inv : Invariant G R) (h : stabilizer G x ≤ F)
    (l : F ≤ normalizer (stabilizer G x : Set G)) (i : (stabilizer G x).relIndex F = p)
    {g u : G} (a : g ∉ normalizer (stabilizer G x : Set G)) (b : (g : G ⧸ F) = u) :
    R x (g • x) ↔ R x (u • x) := by
  obtain ⟨s,hs,t,ht,rfl⟩ := coset_product h l i a b
  rw [mul_smul,mem_stabilizer_iff.mp ht,mul_smul]
  simpa only [mem_stabilizer_iff.mp hs] using inv s x (g • x)

end Cayley.Small

end
end Xu
