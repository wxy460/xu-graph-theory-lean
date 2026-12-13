import XuGraph.Chapter04.EdgeMenger

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (G : UGraph V E) {x y : V} {k : ℕ} {f : E × Bool → ℝ}

theorem paired_project (p : G.symmetric.DirectedWalk x y) :
    ∃ q : G.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges.map Prod.fst := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | @cons a b c e t p ih =>
    obtain ⟨q,v,u⟩ := ih
    have z := (G.symmetric_ends e.1 e.2).symm.trans (G.symmetric.compatible t)
    exact ⟨.cons e.1 z q,congrArg (a :: ·) v,congrArg (e.1 :: ·) u⟩

def cancel (f : E × Bool → ℝ) (e : E × Bool) : ℝ :=
  if f (e.1,!e.2) = 1 then 0 else f e

theorem cancel_inj {e i : E × Bool} (a : cancel f e = 1) (b : cancel f i = 1)
    (h : e.1 = i.1) : e = i := by
  rcases e with ⟨e,s⟩
  rcases i with ⟨i,t⟩
  change e = i at h
  subst i
  cases s <;> cases t <;> simp [cancel] at * <;> grind

variable [Fintype E]

theorem symmetric_cut (S : Set V) : G.symmetric.outSize S = (G.cutFin S).card := by
  rw [show G.cutFin S = univ.filter (· ∈ G.cut S) by ext; simp [G.mem_cutFin],
    card_filter,DGraph.outSize,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  have h := G.sides (S := S) (e := e) (G.ends e).out_eq.symm
  change e ∈ G.cut S ↔ ¬((G.ends e).out.1 ∈ S ↔ (G.ends e).out.2 ∈ S) at h
  rw [Fintype.sum_bool]
  by_cases u : (G.ends e).out.1 ∈ S <;> by_cases v : (G.ends e).out.2 ∈ S <;>
    simp [h,DGraph.Leaves,DGraph.tail,DGraph.head,symmetric,u,v]

theorem symmetric_local (x y : V) : G.symmetric.localEdge x y = G.localEdge x y := by
  unfold DGraph.localEdge localEdge
  rw [show G.symmetric.outSize = _ from funext G.symmetric_cut]

variable [DecidableEq V]

theorem divergence_cancel (h : ∀ a, f a = 0 ∨ f a = 1) (v : V) :
    G.symmetric.divergence (cancel f) v = G.symmetric.divergence f v := by
  unfold DGraph.divergence
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro e _
  rcases h (e,true) with a|a <;> rcases h (e,false) with b|b <;>
    simp [cancel,a,b,symmetric,DGraph.tail,DGraph.head]
  ring

theorem unit_cancel (h : G.symmetric.UnitFlow x y k f) :
    G.symmetric.UnitFlow x y k (cancel f) := by
  refine ⟨fun a => ?_,(G.divergence_cancel h.binary x).trans h.start,fun v i j =>
    (G.divergence_cancel h.binary v).trans (h.middle v i j)⟩
  unfold cancel
  split
  · exact .inl rfl
  exact h.binary _

variable [Fintype V]

theorem project_paths (d : x ≠ y) (h : G.symmetric.UnitFlow x y k f) :
    Chain.EdgePaths G.step x y k := by
  obtain ⟨L,u,n,s,w⟩ := (G.unit_cancel h).paths d
  choose g r t using (fun p : G.symmetric.DirectedWalk x y => G.paired_project p)
  refine ⟨L.map g,by simp [u],?_,?_⟩
  · rw [List.flatMap_map]
    simp_rw [t]
    rw [← List.map_flatMap]
    exact n.map_on fun i a j b => cancel_inj (w i a) (w j b)
  intro q i
  obtain ⟨p,b,rfl⟩ := List.mem_map.mp i
  apply Chain.simple_path (ends := G.ends) (fun _ _ _ z => z)
  unfold Chain.Simple
  rw [r]
  exact s _ b

omit [DecidableEq V] in
theorem edge_realize (d : x ≠ y) : Chain.EdgePaths G.step x y (G.localEdge x y) := by
  obtain ⟨S,f,m,h⟩ := G.symmetric.unit_solution d
  rw [← G.symmetric_local,G.symmetric.min_out_eq m]
  exact G.project_paths d h

omit [DecidableEq V] in
theorem edge_menger (d : x ≠ y) : Chain.eta G.step x y = G.localEdge x y := by
  apply (G.edge_realize d).best
  intro j p
  obtain ⟨S,h⟩ := G.symmetric.min_out_exists d
  rw [← G.symmetric_local,G.symmetric.min_out_eq h,G.symmetric_cut]
  exact G.packing_le_cut h.1 h.2.1 p

omit [DecidableEq V] in
theorem symmetric_eta (d : x ≠ y) : Chain.eta G.step x y = Chain.eta G.symmetric.step x y := by
  rw [G.edge_menger d,G.symmetric.edge_menger d,G.symmetric_local]

omit [DecidableEq V] in
theorem eta_iff (d : x ≠ y) (k : ℕ) : k ≤ Chain.eta G.step x y ↔
    ∀ S : Set V, x ∈ S → y ∉ S → k ≤ (G.cutFin S).card := by
  rw [G.symmetric_eta d,G.symmetric.eta_iff d]
  simp_rw [G.symmetric_cut]

end
end Xu.UGraph
