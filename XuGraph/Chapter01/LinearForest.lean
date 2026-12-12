import XuGraph.Chapter01.PrescribedEdges

namespace Xu.Hamilton
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {F : Finset (Sym2 V)} {S : Finset V}

inductive DisjointPaths (G : SimpleGraph V) : Finset V → Finset (Sym2 V) → Prop
  | nil : DisjointPaths G ∅ ∅
  | add {S F} {x y : V} (p : OrderWalk x y) (simple : p.Simple) (valid : Uses G p)
      (avoid : ∀ v ∈ p.vertices, v ∉ S) (before : DisjointPaths G S F) :
      DisjointPaths G (p.vertices.toFinset ∪ S) (p.edges.toFinset ∪ F)

namespace DisjointPaths

theorem included (h : DisjointPaths G S F) : ∀ e ∈ F, e ∈ G.edgeSet := by
  induction h with
  | nil => simp
  | add p _ valid _ _ ih =>
    intro e m
    rcases mem_union.mp m with m|m
    · exact valid e (List.mem_toFinset.mp m)
    exact ih e m

theorem join (h : DisjointPaths G S F) :
    (S = ∅ ∧ F = ∅) ∨ ∃ x y, ∃ p : OrderWalk x y, p.Simple ∧
      (∀ v, v ∈ p.vertices ↔ v ∈ S) ∧ Keeps F p := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @add S F x y p nd _ avoid _ ih =>
    right
    rcases ih with ⟨rfl,rfl⟩|⟨a,b,r,rd,cover,keep⟩
    · exact ⟨x,y,p,nd,by simp,by simp [Keeps]⟩
    let q : OrderWalk x b := p.append (.cons s(y,a) rfl r)
    have eq : q.vertices = p.vertices ++ r.vertices := Chain.splice_vertices ..
    refine ⟨x,b,q,?_,?_,?_⟩
    · rw [Chain.Simple,eq,List.nodup_append]
      exact ⟨nd,rd,fun v m w n e => avoid v m (e.symm ▸ ((cover w).mp n))⟩
    · intro v;rw [eq,List.mem_append,mem_union,List.mem_toFinset,cover]
    intro e m
    unfold q
    rw [Chain.append_edges,Chain.edges,List.mem_append,List.mem_cons]
    exact (mem_union.mp m).imp List.mem_toFinset.mp (fun t => .inr (keep _ t))

theorem insert_vertex (h : DisjointPaths G S F) (v : V) :
    DisjointPaths G (insert v S) F := by
  by_cases m : v ∈ S
  · rwa [insert_eq_of_mem m]
  have b := add (x := v) (y := v) (.nil v) (List.nodup_singleton _)
    (by simp [Uses,Chain.edges]) (by simpa [Chain.vertices] using m) h
  simpa [Chain.vertices,Chain.edges] using b

theorem fill (h : DisjointPaths G S F) (T : Finset V) : DisjointPaths G (T ∪ S) F := by
  induction T using Finset.induction_on with
  | empty => rwa [empty_union]
  | insert v T _ ih => rw [insert_union];exact ih.insert_vertex v

theorem order [Fintype V] [Nonempty V] (h : DisjointPaths G S F) : PathOrder F := by
  have full := h.fill univ
  rw [union_eq_left.mpr (subset_univ S)] at full
  rcases full.join with ⟨e,_⟩|⟨x,y,p,nd,cover,keep⟩
  · exact (univ_nonempty.ne_empty e).elim
  exact ⟨x,y,p,nd,fun v => (cover v).mpr (mem_univ _),keep⟩

end DisjointPaths

theorem linear_forest_hamilton [Fintype V] (n : 3 ≤ Fintype.card V)
    (paths : DisjointPaths G S F) (high : ∀ x y, x ≠ y → ¬G.Adj x y →
      Fintype.card V + #F ≤ G.degree x + G.degree y) : Through G F := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact prescribed_edges n paths.order paths.included high

abbrev threePath := pendantClique (0 : Fin 3) 1
def oneEdge : Finset (Sym2 (Fin 3)) := {s(0,1)}

theorem printed_forest_counter :
    DisjointPaths threePath {0,1} oneEdge ∧ #oneEdge = 1 ∧
    (∀ x y, x ≠ y → ¬threePath.Adj x y →
      Fintype.card (Fin 3) + #oneEdge ≤ 2*(threePath.degree x + threePath.degree y)) ∧
    ¬HasCycle threePath ∧ ¬Through threePath oneEdge := by
  have no : ¬ HasCycle threePath := pendant_nonhamiltonian (by decide) (by decide)
  have count : #oneEdge = 1 := card_singleton _
  have link : threePath.Adj 0 1 := ⟨by decide,fun _ => rfl,fun e => (by decide : (1 : Fin 3) ≠ 0) e |>.elim⟩
  refine ⟨?_,count,?_,no,fun h => no h.hamiltonian⟩
  · let p : OrderWalk (0 : Fin 3) 1 := .cons s(0,1) rfl (.nil 1)
    have nd : p.Simple := by simp [p,Chain.Simple,Chain.vertices]
    have valid : Uses threePath p := by simp [p,Uses,Chain.edges,link]
    have h := DisjointPaths.add p nd valid (by simp) .nil
    convert h using 1;ext v;simp [p,Chain.vertices]
  have one (x : Fin 3) : 0 < threePath.degree x := by
    apply (threePath.degree_pos_iff_exists_adj x).mpr
    fin_cases x
    · exact ⟨1,link⟩
    · exact ⟨0,link.symm⟩
    exact ⟨1,by unfold threePath pendantClique;simp⟩
  intro x y _ _
  rw [Fintype.card_fin,count]
  have := one x
  have := one y
  omega

end Xu.Hamilton
