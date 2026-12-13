import XuGraph.Chapter06.RevisedFlow
import Mathlib.Data.Int.ModEq

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

def Congruent (k : ℕ) (f g : E → ℤ) := ∀ i, f i ≡ g i [ZMOD (k : ℤ)]

theorem Congruent.symm (h : Congruent k f g) : Congruent k g f := fun i => (h i).symm

theorem Congruent.trans {p : E → ℤ} (h : Congruent k f g) (r : Congruent k g p) :
    Congruent k f p := fun i => (h i).trans (r i)

namespace DGraph

def reviseMod [DecidableEq E] (k : ℕ) (B : Finset E) (f : E → ℤ) (i : E) :=
  if i ∈ B then (k : ℤ) - f i else f i

theorem revise_mod [DecidableEq E] (k : ℕ) (B : Finset E) (f : E → ℤ) :
    Congruent k (revise B f) (reviseMod k B f) := by
  intro i
  by_cases m : i ∈ B <;> simp [revise,reviseMod,m,Int.modEq_iff_dvd]

theorem congr_revise [DecidableEq E] (h : Congruent k f g) (B : Finset E) :
    Congruent k (revise B f) (revise B g) := by
  intro i
  unfold revise
  split
  · exact (h i).neg
  exact h i

variable [Fintype E] [DecidableEq V]

def ModFlow (D : DGraph V E) (k : ℕ) (f : E → ℤ) :=
  ∀ v, (k : ℤ) ∣ D.netFlux f v

def NZMod (D : DGraph V E) (k : ℕ) (f : E → ℤ) :=
  D.ModFlow k f ∧ ∀ i, ¬(k : ℤ) ∣ f i

theorem mod_iff : D.ModFlow k f ↔ ∀ v, (∑ i, if D.tail i = v then f i else 0) ≡
    (∑ i, if D.head i = v then f i else 0) [ZMOD (k : ℤ)] := by
  simp only [ModFlow,netFlux_sums,Int.modEq_iff_dvd]
  exact forall_congr' fun _ => dvd_sub_comm

theorem IntegerFlow.modFlow (h : D.IntegerFlow f) (k : ℕ) : D.ModFlow k f := by
  intro v
  rw [integer_iff.mp h v]
  exact dvd_zero _

theorem ModFlow.congr (h : D.ModFlow k f) (r : Congruent k f g) : D.ModFlow k g := by
  intro x
  have d : (k : ℤ) ∣ D.netFlux g x - D.netFlux f x := by
    rw [netFlux,netFlux,← sum_sub_distrib]
    apply dvd_sum
    intro i _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp (r i)) _
  exact (dvd_sub_left (h x)).mp d

theorem netFlux_rev [DecidableEq E] (B : Finset E) (v : V) :
    (D.reverseEdges B).netFlux (revise B f) v = D.netFlux f v := by
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ B
  · rw [show (D.reverseEdges B).incidence v i = - D.incidence v i from by
      simp only [incidence,Matrix.of_apply,reverseEdges,tail,head,if_pos h,neg_sub]
      rfl]
    rw [revise,if_pos h,neg_mul_neg]
  simp only [incidence,reverseEdges,tail,head,revise,if_neg h,Matrix.of_apply]
  rfl

theorem ModFlow.reverse [DecidableEq E] (h : D.ModFlow k f) (B : Finset E) :
    (D.reverseEdges B).ModFlow k (revise B f) := by
  intro v
  rw [netFlux_rev]
  exact h v

theorem ModFlow.revised [DecidableEq E] (h : D.ModFlow k f) (B : Finset E) :
    (D.reverseEdges B).ModFlow k (reviseMod k B f) :=
  (h.reverse B).congr (revise_mod _ _ _)

theorem ModFlow.change (h : D.ModFlow k f) (d : H.underlying = D.underlying) :
    ∃ g, H.ModFlow k g := by
  classical
  obtain ⟨B,rfl⟩ := D.reorientation H d
  exact ⟨_,h.revised B⟩

theorem NZMod.change (h : D.NZMod k f) (d : H.underlying = D.underlying) :
    ∃ g, H.NZMod k g := by
  classical
  obtain ⟨B,rfl⟩ := D.reorientation H d
  refine ⟨_,h.1.reverse B,fun i => ?_⟩
  by_cases m : i ∈ B <;> simpa [revise,m] using h.2 i

end DGraph

namespace UGraph
variable [Fintype E] [DecidableEq V]

def HasModFlow (G : UGraph V E) (k : ℕ) := ∃ D : DGraph V E, G.IsOrientation D ∧ ∃ f, D.ModFlow k f

def HasNZMod (G : UGraph V E) (k : ℕ) := ∃ D : DGraph V E, G.IsOrientation D ∧ ∃ f, D.NZMod k f

theorem IsOrientation.mod_iff (o : G.IsOrientation D) : G.HasModFlow k ↔ ∃ f, D.ModFlow k f := by
  refine ⟨?_,fun h => ⟨D,o,h⟩⟩
  rintro ⟨H,a,f,b⟩
  exact b.change (Eq.trans o (Eq.symm a))

theorem IsOrientation.nzmod_iff (o : G.IsOrientation D) : G.HasNZMod k ↔ ∃ f, D.NZMod k f := by
  refine ⟨?_,fun h => ⟨D,o,h⟩⟩
  rintro ⟨H,a,f,b⟩
  exact b.change (Eq.trans o (Eq.symm a))

end UGraph

end
end Xu
