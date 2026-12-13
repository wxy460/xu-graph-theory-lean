import XuGraph.Chapter07.CayleySylow
import Mathlib.GroupTheory.IndexNormal

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

variable [Finite G] [hp : Fact p.Prime]

theorem overgroups [MulAction G V] {x : V} (hpG : IsPGroup p G) (a : Full G x)
    (b : Minimal G x) : stabilizer G x ≤ frattini G := by
  simp only [frattini,Order.radical,le_iInf_iff]
  intro L co
  have norm : ∀ K : Subgroup G, IsCoatom K → K.Normal :=
    ((isNilpotent_of_finite_tfae (G := G)).out 0 2).mp hpG.isNilpotent
  haveI := norm L co
  by_contra h
  have t := co.2 _ (show L < L ⊔ stabilizer G x from lt_of_le_not_ge le_sup_left (fun e => h (le_sup_right.trans e)))
  refine co.1 (b L ?_)
  intro y
  obtain ⟨g,rfl⟩ := a y
  obtain ⟨l,hl,r,hr,rfl⟩ := mem_sup_of_normal_left.mp
    (show g ∈ L ⊔ stabilizer G x by rw [t];trivial)
  exact ⟨⟨l,hl⟩,by rw [mul_smul,mem_stabilizer_iff.mp hr];rfl⟩

theorem cyclic_frattini (c : IsCyclic (G ⧸ frattini G)) : IsCyclic G := by
  let q := QuotientGroup.mk' (frattini G)
  obtain ⟨y,t⟩ := isCyclic_iff_exists_zpowers_eq_top.mp c
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) y
  have a : (zpowers g).map q = ⊤ := by
    apply top_unique
    rw [← t]
    exact zpowers_le.mpr ⟨g,mem_zpowers g,rfl⟩
  have k := comap_map_eq q (zpowers g)
  rw [a,comap_top,show q.ker = _ from QuotientGroup.ker_mk' _] at k
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,frattini_nongenerating k.symm⟩

theorem normal_index (hpG : IsPGroup p G) {H : Subgroup G} (e : H.index = p) :
    H.Normal := by
  have i : p ∣ Nat.card G := e ▸ H.index_dvd_card
  have b : Nat.card G ≠ 1 := fun u => hp.out.ne_one (Nat.eq_one_of_dvd_one (u ▸ i))
  obtain ⟨k,t⟩ := IsPGroup.iff_card.mp hpG
  have m := Nat.minFac_prime b
  have r := Nat.minFac_dvd (Nat.card G)
  apply normal_of_index_eq_minFac_card
  rw [e]
  exact ((Nat.prime_dvd_prime_iff_eq m hp.out).mp (m.dvd_of_dvd_pow (by rwa [← t]))).symm

theorem index_alternative {H : Subgroup G} (le : H ≤ frattini G)
    (sz : H.index = p ^ d) (l : d ≤ 3) (n : ¬H.Normal) :
    (frattini G).index = p ^ 2 ∧ H.relIndex (frattini G) = p ∧
      ¬IsCyclic (G ⧸ frattini G) := by
  have a : ¬IsCyclic (G ⧸ frattini G) := by
    intro c
    haveI := cyclic_frattini c
    letI := IsCyclic.commGroup (α := G)
    exact n (by infer_instance)
  have u := relIndex_mul_index le
  rw [sz] at u
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow hp.out).mp (show (frattini G).index ∣ p ^ d from
    ⟨_,by rw [← u,mul_comm]⟩)
  obtain ⟨j,_,f⟩ := (Nat.dvd_prime_pow hp.out).mp (show H.relIndex (frattini G) ∣ p ^ d from
    ⟨_,u.symm⟩)
  have il : 1 < i := by
    by_contra! q
    apply a
    apply isCyclic_of_card_dvd_prime (p := p)
    rw [← index_eq_card,e]
    simpa using pow_dvd_pow p q
  have jl : 0 < j := by
    by_contra! q
    have h := le.antisymm (relIndex_eq_one.mp (by rw [f,show j = 0 by omega,pow_zero]))
    exact n (h ▸ (inferInstance : (frattini G).Normal))
  rw [f,e,← pow_add] at u
  have s := Nat.pow_right_injective hp.out.one_lt u
  rw [e,f,show i = 2 by omega,show j = 1 by omega,pow_one]
  exact ⟨rfl,rfl,a⟩

end Cayley.Small

end
end Xu
