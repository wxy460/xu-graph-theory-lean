import XuGraph.Chapter04.PathPacking

namespace Xu.DGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (D : DGraph V E) {x y : V} {k : ℕ} {f : E → ℝ}

def flipped (f : E → ℝ) : DGraph V E :=
  ⟨D.vertices,fun e => if f e = 0 then D.ends e else (D.ends e).swap⟩

def toggle (f : E → ℝ) (L : List E) (a : E) := if a ∈ L then 1-f a else f a

variable [Fintype E] [DecidableEq V]

theorem toggle_divergence (h : D.UnitFlow x y k f)
    (p : (D.flipped f).DirectedWalk x y) (s : p.Trail) (v : V) :
    D.divergence (toggle f p.edges) v = D.divergence f v +
      ((if x = v then 1 else 0) - (if y = v then 1 else 0)) := by
  rw [← (D.flipped f).telescope_set p s,divergence,divergence]
  rw [show ∑ i ∈ p.edges.toFinset, (D.flipped f).contribution 1 v i =
      ∑ i, if i ∈ p.edges.toFinset then (D.flipped f).contribution 1 v i else 0 by
        rw [sum_ite_mem,univ_inter]]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases m : e ∈ p.edges
  · simp only [toggle,List.mem_toFinset,m,↓reduceIte]
    rcases h.binary e with z|z <;>
      simp [contribution,flipped,head,tail,z]
  simp [toggle,m]

theorem toggle_flow (h : D.UnitFlow x y k f) (d : x ≠ y)
    (p : (D.flipped f).DirectedWalk x y) (s : p.Trail) :
    D.UnitFlow x y (k+1) (toggle f p.edges) := by
  refine ⟨fun e => ?_,?_,fun v i j => ?_⟩
  · by_cases t : e ∈ p.edges <;> rcases h.binary e with z|z <;> simp [toggle,t,z]
  · rw [D.toggle_divergence h p s,h.start]
    simp [d.symm]
  rw [D.toggle_divergence h p s,h.middle v i j]
  simp [Ne.symm i,Ne.symm j]

variable [Fintype V]

theorem flipped_reaches (h : D.UnitFlow x y k f)
    (b : ∀ S : Set V, x ∈ S → y ∉ S → k < D.outSize S) :
    (D.flipped f).Reaches x y := by
  apply ((D.flipped f).reach_iff_cut x y).mpr
  intro S i j
  by_contra bad
  have eq : (D.outSize S : ℝ) = D.outWeight f S - D.inWeight f S := by
    rw [outSize,outWeight,inWeight,← sum_sub_distrib,Nat.cast_sum]
    apply sum_congr rfl
    intro e _
    have r : ¬ (D.flipped f).Leaves S e := fun t => bad ⟨e,t⟩
    rcases h.binary e with z|z
    · have u : ¬ D.Leaves S e := by simpa [Leaves,flipped,tail,head,z] using r
      simp [u,z]
    have u : ¬ D.Enters S e := by
      intro a
      exact r (by simpa [Leaves,flipped,tail,head,z] using And.intro a.2 a.1)
    by_cases w : D.Leaves S e <;> simp [w,u,z]
  have a : (k : ℝ) < D.outSize S := by exact_mod_cast b S i j
  exact a.ne ((h.cut i j).trans eq.symm)

theorem direct_flow (d : x ≠ y) (b : ∀ S : Set V, x ∈ S → y ∉ S → k ≤ D.outSize S) :
    ∃ f, D.UnitFlow x y k f := by
  induction k with
  | zero => exact ⟨fun _ => 0,fun _ => Or.inl rfl,by simp [divergence],by simp [divergence]⟩
  | succ k ih =>
    obtain ⟨f,h⟩ := ih (fun S i j => le_of_lt (b S i j))
    obtain ⟨p⟩ := Chain.of_reach (R := (D.flipped f).step) (D.flipped_reaches h b)
    obtain ⟨q,m,_⟩ := p.erase_repetitions
    exact ⟨_,D.toggle_flow h d q (q.simple_path (D.flipped f).compatible m).1⟩

omit [DecidableEq V] in
theorem direct_paths (d : x ≠ y) (b : ∀ S : Set V, x ∈ S → y ∉ S → k ≤ D.outSize S) :
    Chain.EdgePaths D.step x y k := by
  obtain ⟨_,h⟩ := D.direct_flow d b
  obtain ⟨L,t,u,w,_⟩ := h.paths d
  exact ⟨L,t,u,fun p i => p.simple_path D.compatible (w p i)⟩

omit [DecidableEq V] in
theorem direct_edge_menger (d : x ≠ y) : Chain.eta D.step x y = D.localEdge x y := by
  have l : ∀ S : Set V, x ∈ S → y ∉ S → D.localEdge x y ≤ D.outSize S :=
    fun S i j => Nat.sInf_le (s := {k | ∃ T, x ∈ T ∧ y ∉ T ∧ D.outSize T = k}) ⟨S,i,j,rfl⟩
  apply (D.direct_paths d l).best
  intro j h
  have t : {k | ∃ T, x ∈ T ∧ y ∉ T ∧ D.outSize T = k}.Nonempty :=
    ⟨_,{x},rfl,d.symm,rfl⟩
  obtain ⟨S,i,u,v⟩ := Nat.sInf_mem t
  exact (D.packing_le_out i u h).trans v.le

end
end Xu.DGraph
