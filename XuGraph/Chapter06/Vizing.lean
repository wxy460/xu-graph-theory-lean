import XuGraph.Chapter06.FanCounts

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

variable [Fintype E] [DecidableEq V] [Fintype V]

theorem EdgeObstacle.triple (o : G.EdgeObstacle S e c x y) (t : G.maxDegree ≤ k) :
    ∃ z, y ≠ z ∧ G.Adj x z ∧ 2*k+2 ≤ G.degree x + G.degree y + G.degree z := by
  have hx : G.Inc e x := by simp [Inc,o.ends]
  have hy : G.Inc e y := by simp [Inc,o.ends]
  obtain ⟨i,a⟩ := o.enough t hx
  obtain ⟨j,b⟩ := o.enough t hy
  have r : G.FanReach S e c x y y := .refl
  obtain ⟨f,_,z,g,s,_,d⟩ := o.expand r b
  refine ⟨z,d,⟨f,g⟩,?_⟩
  let P := G.omittedColors (S \ {e}) c
  have u : Disjoint (P x) (P y) :=
    disjoint_left.mpr fun _ l m => o.disjoint_center r (mem_omittedColors.mp l) (mem_omittedColors.mp m)
  have v : Disjoint (P x ∪ P y) (P z) := by
    apply disjoint_left.mpr
    intro w n q
    rcases mem_union.mp n with l|l
    · exact o.disjoint_center s (mem_omittedColors.mp l) (mem_omittedColors.mp q)
    exact d (o.disjoint_leaves a r s (mem_omittedColors.mp l) (mem_omittedColors.mp q))
  have l := card_le_univ (P x ∪ P y ∪ P z)
  rw [card_union_of_disjoint v,card_union_of_disjoint u,Fintype.card_fin] at l
  have m := missing_strict o.loops S c hx
  have n := missing_strict o.loops S c hy
  have q := missing_degree o.loops (S \ {e}) c z
  unfold P at l
  omega

theorem EdgeObstacle.shannon (o : G.EdgeObstacle S e c x y) (t : 3*G.maxDegree ≤ 2*k+1) :
    False := by
  obtain ⟨z,_,_,r⟩ := o.triple (by omega)
  have i := G.degree_top x
  have j := G.degree_top y
  have a := G.degree_top z
  omega

theorem edge_bound_of_obstacles (l : G.Loopless) (d : G.maxDegree ≤ k)
    (reject : ∀ S e (c : E → Fin k) x y, G.EdgeObstacle S e c x y → False) :
    G.chiEdge ≤ k := by
  apply chiEdge_le.mpr
  by_cases h : k = 0
  · have u : IsEmpty E := by
      constructor
      intro e
      obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
      have p : e ∈ G.incidentEdges x :=
        mem_filter.mpr ⟨mem_univ _,by simp [Inc,← a]⟩
      have v := card_pos.mpr ⟨e,p⟩
      rw [G.incident_card l] at v
      have s := G.degree_top x
      omega
    exact ⟨isEmptyElim,fun e => isEmptyElim e⟩
  have build (S : Finset E) : ∃ c : E → Fin k, G.EdgeProper S c := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ⟨0,Nat.pos_of_ne_zero h⟩,fun _ i => (notMem_empty _ i).elim⟩
    | @insert f S m ih =>
      obtain ⟨c,t⟩ := ih
      obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends f)
      by_contra n
      apply reject (↑(insert f S) : Set E) f c x y
      refine ⟨l,mem_insert_self ..,a.symm,t.mono ?_,n⟩
      intro g b
      exact (mem_insert.mp b.1).resolve_left b.2
  obtain ⟨c,r⟩ := build univ
  rw [coe_univ] at r
  exact ⟨c,edge_proper_univ.mp r⟩

theorem max_edge_bound (l : G.Loopless) (b : ∀ x y, (G.bundle x y).card ≤ m) :
    G.chiEdge ≤ G.maxDegree + m :=
  edge_bound_of_obstacles l (Nat.le_add_right ..) (fun _ _ _ x _ h => h.vizing (b x) le_rfl)

theorem vizing_multi (l : G.Loopless) :
    G.maxDegree ≤ G.chiEdge ∧ G.chiEdge ≤ G.maxDegree + G.maxMultiplicity :=
  ⟨l.edge_lower,max_edge_bound l G.bundle_le_max⟩

theorem vizing (s : G.Simple) :
    G.maxDegree ≤ G.chiEdge ∧ G.chiEdge ≤ G.maxDegree + 1 :=
  ⟨Loopless.edge_lower (G := G) s.1,max_edge_bound s.1 (Simple.bundle_le s)⟩

theorem Simple.classify (s : G.Simple) : G.ClassOne ∨ G.ClassTwo := by
  obtain ⟨a,b⟩ := vizing s
  by_cases t : G.chiEdge = G.maxDegree
  · exact .inl ⟨s,t⟩
  exact .inr ⟨s,by omega⟩

theorem shannon (l : G.Loopless) : 2*G.chiEdge ≤ 3*G.maxDegree := by
  have h : G.chiEdge ≤ 3*G.maxDegree/2 :=
    edge_bound_of_obstacles l (by omega) (fun _ _ _ _ _ a => a.shannon (by omega))
  omega

end Xu.UGraph
