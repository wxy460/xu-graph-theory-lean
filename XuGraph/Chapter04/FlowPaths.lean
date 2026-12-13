import XuGraph.Chapter04.UnitFlow

namespace Xu.DGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (D : DGraph V E) {x y : V} {k : ℕ} {f : E → ℝ}

def removePath (f : E → ℝ) (p : D.DirectedWalk x y) (a : E) :=
  if a ∈ p.edges then 0 else f a

variable [Fintype E] [DecidableEq V]

theorem divergence_remove (p : D.DirectedWalk x y) (h : p.Trail) (u : ∀ e ∈ p.edges, f e = 1)
    (v : V) : D.divergence (D.removePath f p) v =
      D.divergence f v - ((if x = v then 1 else 0) - (if y = v then 1 else 0)) := by
  rw [← D.telescope_set p h,divergence,divergence]
  rw [show ∑ i ∈ p.edges.toFinset, D.contribution 1 v i =
      ∑ i, if i ∈ p.edges.toFinset then D.contribution 1 v i else 0 by rw [sum_ite_mem,univ_inter]]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  by_cases m : e ∈ p.edges
  · simp [removePath,m,u _ m,contribution]
  simp [removePath,m]

theorem UnitFlow.remove {D : DGraph V E} (h : D.UnitFlow x y (k+1) f) (d : x ≠ y)
    (p : D.DirectedWalk x y) (t : p.Trail) (u : ∀ i ∈ p.edges, f i = 1) :
    D.UnitFlow x y k (D.removePath f p) := by
  refine ⟨fun e => ?_,?_,fun v a b => ?_⟩
  · by_cases i : e ∈ p.edges
    · exact .inl (if_pos i)
    simpa [removePath,i] using h.binary e
  · rw [D.divergence_remove p t u,h.start]
    simp [d.symm]
  rw [D.divergence_remove p t u,h.middle v a b]
  simp [Ne.symm a,Ne.symm b]

variable [Fintype V]

theorem UnitFlow.cut {D : DGraph V E} (h : D.UnitFlow x y k f) {S : Set V}
    (m : x ∈ S) (n : y ∉ S) :
    (k : ℝ) = D.outWeight f S - D.inWeight f S := by
  rw [← D.total_divergence,sum_eq_single_of_mem x (Set.mem_toFinset.mpr m),h.start]
  exact fun v i t => h.middle _ t (fun z => n (z ▸ Set.mem_toFinset.mp i))

theorem UnitFlow.path {D : DGraph V E} (h : D.UnitFlow x y (k+1) f) :
    ∃ p : D.DirectedWalk x y, p.Simple ∧ ∀ e ∈ p.edges, f e = 1 := by
  apply D.via_simple
  apply (D.via_cut _).mpr
  intro S i j
  by_contra w
  have zero : D.outWeight f S = 0 := by
    apply sum_eq_zero
    intro e _
    by_cases m : D.Leaves S e
    · exact (if_pos m).trans ((h.binary e).resolve_right (fun y => w ⟨_,y,m⟩))
    exact if_neg m
  have pos : 0 ≤ D.inWeight f S := by
    apply sum_nonneg
    intro e _
    by_cases m : D.Enters S e <;> rcases h.binary e with t|t <;> simp [t,m]
  have eq := h.cut i j
  rw [zero,Nat.cast_add,Nat.cast_one] at eq
  linarith [Nat.cast_nonneg (α := ℝ) k]

theorem UnitFlow.extract {D : DGraph V E} (h : D.UnitFlow x y k f) (d : x ≠ y) :
    ∃ (L : List (D.DirectedWalk x y)) (g : E → ℝ), L.length = k ∧ (L.flatMap Chain.edges).Nodup ∧
      (∀ p ∈ L, p.Simple) ∧ (∀ e ∈ L.flatMap Chain.edges, f e = 1) ∧
      D.UnitFlow x y 0 g ∧ ∀ e, g e = if e ∈ L.flatMap Chain.edges then 0 else f e := by
  induction k generalizing f with
  | zero => exact ⟨[],f,by simp [h]⟩
  | succ k ih =>
    obtain ⟨p,s,t⟩ := h.path
    have a := (p.simple_path D.compatible s).1
    obtain ⟨L,r,m,n,o,g,z,b⟩ := ih (h.remove d p a t)
    refine ⟨p :: L,r,by simp [m],?_,by simp [s];exact o,?_,z,?_⟩
    · rw [List.flatMap_cons,List.nodup_append]
      refine ⟨a,n,?_⟩
      rintro e i _ j rfl
      have v := g _ j
      simp [removePath,i] at v
    · intro e i
      rcases List.mem_append.mp i with w|w
      · exact t e w
      have u := g _ w
      unfold removePath at u
      split at u
      · exact (zero_ne_one u).elim
      exact u
    intro e
    by_cases i : e ∈ p.edges <;> simp [b,removePath,i]

theorem UnitFlow.paths {D : DGraph V E} (h : D.UnitFlow x y k f) (d : x ≠ y) :
    ∃ L : List (D.DirectedWalk x y), L.length = k ∧ (L.flatMap Chain.edges).Nodup ∧
      (∀ p ∈ L, p.Simple) ∧ ∀ e ∈ L.flatMap Chain.edges, f e = 1 := by
  obtain ⟨L,_,i,j,s,t,_⟩ := h.extract d
  exact ⟨L,i,j,s,t⟩

end
end Xu.DGraph
