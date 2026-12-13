import XuGraph.Chapter04.CostCriterion

namespace Xu
variable {V E : Type*}

namespace DGraph
variable (D : DGraph V E) (A : E → Prop) (w : E → ℝ)
  {x y : V} [Fintype E]

theorem least_between (h : D.Conservative A w) (p : D.DirectedWalk x y) (a : D.Allowed A p) :
    ∃ q : D.DirectedWalk x y, D.Allowed A q ∧ q.Simple ∧
      ∀ r : D.DirectedWalk x y, D.Allowed A r → q.pathWeight w ≤ r.pathWeight w := by
  obtain ⟨_,rfl,q,u,v,t⟩ := D.least_from A w h (fun i => x = i) (y := y) ⟨x,rfl,p,a⟩
  exact ⟨q,u,v,t _ rfl⟩

theorem tight_potential [Fintype V] (h : D.Conservative A w) (p : D.DirectedWalk x y)
    (a : D.Allowed A p)
    (m : ∀ q : D.DirectedWalk x y, D.Allowed A q → q.Simple → p.pathWeight w ≤ q.pathWeight w) :
    ∃ π, D.FeasiblePotential A w π ∧ π y - π x = p.pathWeight w := by
  classical
  let R := fun z => ∃ q : D.DirectedWalk x z, D.Allowed A q
  have best (z : V) : ∃ c : ℝ, R z →
      (∃ q : D.DirectedWalk x z, D.Allowed A q ∧ q.Simple ∧ q.pathWeight w = c) ∧
      ∀ q : D.DirectedWalk x z, D.Allowed A q → c ≤ q.pathWeight w := by
    by_cases e : R z
    · obtain ⟨q,b⟩ := e
      obtain ⟨r,u,v,l⟩ := D.least_between A w h q b
      exact ⟨_,fun _ => ⟨⟨r,u,v,rfl⟩,l⟩⟩
    exact ⟨0,fun f => (e f).elim⟩
  choose d hd using best
  obtain ⟨φ,g⟩ := D.potential_of_conservative A w h
  obtain ⟨K,b⟩ := (Set.finite_range (fun z => d z - φ z)).bddAbove
  let π := fun z => if R z then d z else φ z + K
  have hp : D.FeasiblePotential A w π := by
    intro i u
    by_cases e : R (D.tail i)
    · obtain ⟨q,v,_,l⟩ := (hd _ e).1
      have s : D.ends i = (D.tail i,D.head i) := rfl
      have t : D.Allowed A (q.snoc i s) := by
        intro j k
        simp [Chain.snoc,Chain.append_edges,Chain.edges] at k
        exact k.elim (v j) (fun r => r.symm ▸ u)
      have r : R (D.head i) := ⟨_,t⟩
      simpa [π,e,r,Chain.weight_snoc,l] using (hd _ r).2 _ t
    have z : d (D.head i) - φ (D.head i) ≤ K := b (Set.mem_range_self _)
    simp only [π,if_neg e]
    split <;> linarith [g i u]
  refine ⟨π,hp,le_antisymm (by linarith [D.potential_lower A w hp p a]) ?_⟩
  have t : D.Allowed A (.nil x) := by simp [Allowed,Chain.edges]
  have u : R x := ⟨_,t⟩
  have v : R y := ⟨p,a⟩
  have dx : d x ≤ 0 := by simpa [Chain.pathWeight,Chain.edges] using (hd _ u).2 _ t
  obtain ⟨q,i,j,l⟩ := (hd _ v).1
  simp only [π,if_pos u,if_pos v]
  linarith [m q i j]

end DGraph
end Xu
