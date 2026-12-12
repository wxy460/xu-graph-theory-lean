import XuGraph.Chapter02.Cayley
import XuGraph.Chapter02.Prim

namespace Xu
open Finset
variable {V E W : Type*}

theorem UGraph.tree_count_bound (G : UGraph V E) [Fintype V] [Fintype E]
    (h : G.Simple) : G.treeCount ≤ G.order ^ (G.order-2) := by
  classical
  by_cases n : 2 ≤ G.order
  · let A := {s : Sym2 V // ¬s.IsDiag}
    let K : UGraph V A := ⟨G.vertices,Subtype.val⟩
    have full : K.Complete := ⟨⟨fun e => e.property,Subtype.val_injective⟩,
      fun x y d => ⟨⟨s(x,y),fun a => d (Sym2.mk_isDiag_iff.mp a)⟩,rfl⟩⟩
    let f : E ↪ A := ⟨fun e => ⟨G.ends e,h.1 e⟩,fun _ _ a => h.2 (congrArg Subtype.val a)⟩
    change G.treeCount ≤ K.order ^ (K.order-2)
    rw [← K.cayley full n]
    refine card_le_card_of_injOn (Finset.map f) ?_ (map_injective f).injOn
    intro T m
    have t := G.trees_mem.mp m
    apply K.trees_mem.mpr
    apply (K.onEdges (T.map f)).tree_size.mpr
    refine ⟨fun x y => Relation.ReflTransGen.mono (r := (G.onEdges T).Adj)
      (fun _ _ ⟨e,eq⟩ => ⟨⟨f e.val,mem_map_of_mem _ e.property⟩,eq⟩) (t.1 x y),?_⟩
    rw [size,Fintype.card_coe,card_map]
    exact G.spanning_tree_size t
  have z : G.spanningTrees ⊆ {∅} := by
    intro T m
    have eq := G.spanning_tree_size (G.trees_mem.mp m)
    exact mem_singleton.mpr (card_eq_zero.mp (by omega))
  simpa [show G.order-2=0 by omega,treeCount] using card_le_card z

namespace DGraph
variable [DecidableEq V] [DecidableEq E] [LinearOrder W] (D : DGraph V E)
  (w : E → W) (es : List E) (r : V)

theorem prim_partial (all : ∀ e, e ∈ es) (n : ℕ) :
    ∃ k ≤ n, D.PrimGood w r k (D.primRun w es r n) := by
  induction n with
  | zero =>
    refine ⟨0,le_rfl,?_⟩
    simp [primRun,PrimGood]
    exact ⟨.refl,.start⟩
  | succ n ih =>
    obtain ⟨k,l,t⟩ := ih
    rw [primRun]
    cases h : D.primPick w es (D.primRun w es r n).seen with
    | none => exact ⟨k,by omega,t⟩
    | some a => exact ⟨k+1,by omega,D.prim_progress w es r all t h⟩

variable [Fintype V]

theorem prim_cover (all : ∀ e, e ∈ es) :
    (D.primRun w es r (D.order-1)).seen = univ ↔ D.Connected := by
  haveI := D.vertices
  have p : 0 < D.order := Fintype.card_pos
  constructor
  · intro eq
    obtain ⟨k,_,g⟩ := D.prim_partial w es r all (D.order-1)
    have reach (x) : D.underlying.related.r r x :=
      Relation.ReflTransGen.mono (r := (D.underlying.onEdges (D.prim w es r)).Adj)
        (p := D.underlying.Adj) (fun _ _ ⟨e,a⟩ => ⟨e.val,a⟩)
        (g.2.2.2.2.1 x (eq.symm ▸ mem_univ _))
    exact D.connected_underlying.mpr fun x y =>
      D.underlying.related.trans (D.underlying.related.symm (reach x)) (reach y)
  intro c
  have sz := (D.prim_good w es r all c _ (by omega : D.order-1 < D.order)).1
  exact eq_univ_of_card _ (sz.trans (Nat.sub_add_cancel p))

theorem prim_spanning [Fintype E] (all : ∀ e, e ∈ es) (c : D.Connected) :
    D.underlying.SpanningTree (D.prim (fun _ => 1 : E → ℕ) es r) :=
  (D.prim_correct _ es r all c).1

end DGraph
end Xu
