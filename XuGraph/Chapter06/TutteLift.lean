import XuGraph.Chapter06.FlowDescent
import XuGraph.Chapter06.ColorPotentials

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph

theorem residue_lift {a b : ℤ} (h : a ≡ b [ZMOD (k : ℤ)]) (p : 0 ≤ a) (u : a < k)
    (r : |b| < k) : b = if b < 0 then a - k else a := by
  have t := abs_lt.mp r
  split
  · have z : b + k ≡ a [ZMOD (k : ℤ)] := Int.add_modulus_modEq_iff.mpr h.symm
    rw [Int.ModEq,Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt p u] at z
    omega
  rw [Int.ModEq,Int.emod_eq_of_lt p u,Int.emod_eq_of_lt (by omega) t.2] at h
  exact h.symm

variable [Fintype E] [DecidableEq V] [Fintype V]

theorem ModFlow.lift (h : D.ModFlow k f) (a : 0 < k) :
    ∃ g, D.KFlow k g ∧ Congruent k f g := by
  let P := fun n : ℕ => ∃ g, Congruent k f g ∧ (∀ i, |g i| < k) ∧ (D.loss g).toNat = n
  have e : ∃ n, P n := by
    let g := fun i => f i % (k : ℤ)
    refine ⟨_,g,fun i => (Int.mod_modEq _ _).symm,fun i => ?_,rfl⟩
    have u : 0 < (k : ℤ) := by omega
    unfold g
    rw [abs_of_nonneg (Int.emod_nonneg _ u.ne')]
    exact Int.emod_lt_of_pos _ u
  obtain ⟨g,c,b,d⟩ := Nat.find_spec e
  refine ⟨g,⟨?_,b⟩,c⟩
  by_contra n
  obtain ⟨p,r,t,y⟩ := (h.congr c).smaller b n
  have m := Nat.find_min' e (m := (D.loss p).toNat) ⟨p,c.trans r,t,rfl⟩
  have q := D.loss_nonneg p
  omega

theorem ModFlow.positive [DecidableEq E] (h : D.ModFlow k f) (a : 0 < k)
    (l : ∀ e, 0 < f e) (b : ∀ e, f e < k) :
    ∃ B, (D.reverseEdges B).PositiveFlow k (reviseMod k B f) := by
  obtain ⟨g,v,r⟩ := h.lift a
  let B := univ.filter fun i => g i < 0
  have form (i) := residue_lift (r i) (l i).le (b i) (v.2 i)
  have pos : ∀ i, 0 < reviseMod k B f i := by
    intro i
    rw [reviseMod]
    split
    · exact sub_pos.mpr (b _)
    exact l i
  have t : revise B g = reviseMod k B f := by
    funext i
    have r := form i
    by_cases m : g i < 0
    · rw [if_pos m] at r
      simp only [revise,reviseMod,B,mem_filter,mem_univ,true_and,if_pos m]
      omega
    rw [if_neg m] at r
    simp only [revise,reviseMod,B,mem_filter,mem_univ,true_and,if_neg m]
    exact r
  exact ⟨B,t ▸ v.reverse B,pos⟩

omit [Fintype V] in
theorem NZFlow.modular (h : D.NZFlow k f) : D.NZMod k f :=
  ⟨h.1.1.modFlow k,fun i d => nz_residue (h.2 i) (h.1.2 i) d.modEq_zero_int⟩

theorem NZMod.lift (h : D.NZMod k f) (a : 0 < k) :
    ∃ g, D.NZFlow k g ∧ Congruent k f g := by
  obtain ⟨g,v,r⟩ := h.1.lift a
  refine ⟨g,⟨v,fun i q => h.2 i ((r i).dvd_iff.mpr ?_)⟩,r⟩
  rw [q]
  exact dvd_zero _

end DGraph

theorem UGraph.nz_iff_mod [Fintype V] [Fintype E] [DecidableEq V] (a : 0 < k) :
    G.HasNZFlow k ↔ G.HasNZMod k := by
  constructor
  · rintro ⟨D,o,f,h⟩
    exact ⟨D,o,f,h.modular⟩
  rintro ⟨D,o,f,h⟩
  obtain ⟨g,n,_⟩ := h.lift a
  exact ⟨D,o,g,n⟩

end
end Xu
