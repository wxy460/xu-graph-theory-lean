import XuGraph.Chapter06.IntegerFlow
import XuGraph.Chapter04.FlowPaths

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable [Fintype E] [DecidableEq V] [Fintype V]

theorem positive_flux (h : ¬D.IntegerFlow f) : ∃ x, 0 < D.netFlux f x := by
  rw [integer_iff] at h
  push Not at h
  obtain ⟨x,n⟩ := h
  by_contra! u
  have t := sum_neg' (s := univ) (f := D.netFlux f) (fun v _ => u v)
    ⟨x,mem_univ _,lt_of_le_of_ne (u x) n⟩
  rw [sum_netFlux] at t
  exact (lt_irrefl _ t)

theorem deficit_path (a : ∀ e, 0 ≤ f e) (h : 0 < D.netFlux f x) :
    ∃ y, D.netFlux f y < 0 ∧ ∃ p : D.DirectedWalk x y, p.Simple ∧
      ∀ i ∈ p.edges, 0 < f i := by
  let S := univ.filter fun y => D.Via (fun i => 0 < f i) x y
  have mem (y) : y ∈ S ↔ D.Via (fun i => 0 < f i) x y := by simp only [S,mem_filter,mem_univ,true_and]
  have i : x ∈ S := (mem x).mpr .refl
  suffices ∃ y ∈ S, D.netFlux f y < 0 by
    obtain ⟨y,j,u⟩ := this
    exact ⟨y,u,D.via_simple _ ((mem _).mp j)⟩
  by_contra! b
  have pos := sum_pos' (f := D.netFlux f) b ⟨x,i,h⟩
  rw [netFlux_cut] at pos
  apply (not_le_of_gt pos)
  apply sum_nonpos
  intro e _
  by_cases n : 0 < f e
  · have enter (q : D.tail e ∈ S) : D.head e ∈ S :=
      (mem _).mpr (((mem _).mp q).tail ⟨e,n,rfl⟩)
    split_ifs <;> first | omega | exact (‹D.head e ∉ S› (enter ‹_›)).elim
  simp [show f e = 0 by have := a e; omega]

variable [DecidableEq E]

def lessPath (f : E → ℤ) (p : D.DirectedWalk x y) (k : ℕ) (i : E) :=
  f i - if i ∈ p.edges then (k : ℤ) else 0

omit [Fintype V] in
theorem lessPath_formula (p : D.DirectedWalk x y) (t : p.Trail) (v : V) :
    D.netFlux (lessPath f p k) v = D.netFlux f v -
      ((if x = v then (k : ℤ) else 0) - (if y = v then (k : ℤ) else 0)) := by
  have tel : (∑ e ∈ p.edges.toFinset, D.incidence v e * k) =
      ((if x = v then (k : ℤ) else 0) - (if y = v then (k : ℤ) else 0)) := by
    apply Int.cast_injective (α := ℝ)
    simpa [contribution,incidence,sub_mul,ite_mul] using D.telescope_set p t (k : ℝ) v
  simp only [netFlux,lessPath,mul_sub,sum_sub_distrib,← tel]
  congr 1
  simp [mul_ite,← sum_filter]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

end DGraph

end
end Xu
