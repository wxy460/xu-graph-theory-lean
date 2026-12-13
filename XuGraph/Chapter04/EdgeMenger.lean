import XuGraph.Chapter04.PathPacking

namespace Xu.DGraph
open scoped Classical
variable {V E : Type*} (D : DGraph V E) {x y : V} [Fintype E]

theorem complement_out (S : Set V) : D.outSize Sᶜ = D.inSize S := by
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;> simp [Leaves,Enters,a,b]

theorem complement_in (S : Set V) : D.inSize Sᶜ = D.outSize S := by
  rw [← D.complement_out,compl_compl]

variable [Fintype V]

theorem min_out_exists (d : x ≠ y) : ∃ S, D.LeastOut x y S := by
  obtain ⟨S,_,h,_⟩ := D.unit_solution d
  exact ⟨S,h⟩

theorem localEdge_le {S : Set V} (a : x ∈ S) (b : y ∉ S) : D.localEdge x y ≤ D.outSize S := by
  obtain ⟨T,i,j,h⟩ := D.min_out_exists (show x ≠ y from fun e => b (e ▸ a))
  rw [localEdge,minSeparator_eq i j h]
  exact h S a b

omit [Fintype V] in
theorem min_out_eq {S : Set V} (m : D.LeastOut x y S) : D.localEdge x y = D.outSize S :=
  minSeparator_eq m.1 m.2.1 m.2.2

theorem unit_paths [DecidableEq V] {n : ℕ} {f : E → ℝ}
    (d : x ≠ y) (h : D.UnitFlow x y n f) : Chain.EdgePaths D.step x y n := by
  obtain ⟨P,t,u,w,_⟩ := h.paths d
  exact ⟨P,t,u,fun p i => p.simple_path D.compatible (w p i)⟩

theorem edge_realize (d : x ≠ y) : Chain.EdgePaths D.step x y (D.localEdge x y) := by
  obtain ⟨S,f,m,h⟩ := D.unit_solution d
  rw [D.min_out_eq m]
  exact D.unit_paths d h

theorem packing_le_local (d : x ≠ y) {k : ℕ} (p : Chain.EdgePaths D.step x y k) :
    k ≤ D.localEdge x y := by
  obtain ⟨S,h⟩ := D.min_out_exists d
  rw [D.min_out_eq h]
  exact D.packing_le_out h.1 h.2.1 p

theorem edge_menger (d : x ≠ y) : Chain.eta D.step x y = D.localEdge x y :=
  (D.edge_realize d).best fun _ => D.packing_le_local d

theorem edge_paths_iff (d : x ≠ y) (k : ℕ) : Chain.EdgePaths D.step x y k ↔
    ∀ S : Set V, x ∈ S → y ∉ S → k ≤ D.outSize S := by
  refine ⟨fun h _ i j => D.packing_le_out i j h,fun h => ?_⟩
  obtain ⟨S,m⟩ := D.min_out_exists d
  exact (D.edge_realize d).mono (by rw [D.min_out_eq m];exact h S m.1 m.2.1)

theorem eta_iff (d : x ≠ y) (k : ℕ) : k ≤ Chain.eta D.step x y ↔
    ∀ S : Set V, x ∈ S → y ∉ S → k ≤ D.outSize S := by
  rw [D.edge_menger d,← D.edge_paths_iff d]
  exact ⟨(D.edge_realize d).mono,D.packing_le_local d⟩

theorem both_directions (d : x ≠ y) (k : ℕ) :
    (k ≤ Chain.eta D.step x y ∧ k ≤ Chain.eta D.step y x) ↔
    ∀ S : Set V, x ∈ S → y ∉ S → k ≤ min (D.outSize S) (D.inSize S) := by
  rw [D.eta_iff d,D.eta_iff d.symm]
  constructor
  · rintro ⟨u,v⟩ S i j
    exact le_min (u S i j) (by rw [← D.complement_out];exact v Sᶜ j (fun n => n i))
  intro u
  refine ⟨fun S i j => (le_min_iff.mp (u S i j)).1,fun S i j => ?_⟩
  rw [← D.complement_in]
  exact (le_min_iff.mp (u Sᶜ j (fun n => n i))).2

end Xu.DGraph
