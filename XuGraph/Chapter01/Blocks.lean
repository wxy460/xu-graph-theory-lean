import XuGraph.Chapter01.Connectivity
import Mathlib.Combinatorics.SimpleGraph.Bipartite

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E)

def deletedEdge (e : E) : UGraph V {a : E // a ≠ e} :=
  ⟨G.vertices,fun a => G.ends a⟩

def Bridge (e : E) := G.components < (G.deletedEdge e).components

def ConnectedEdge (e : E) := ¬G.Bridge e

def withoutVertex (x : V) : Setoid {y : V // y ≠ x} where
  r := Relation.ReflTransGen (fun a b => G.Adj a.val b.val)
  iseqv := ⟨fun _ => .refl, fun r => Relation.ReflTransGen.symmetric
    (r := fun a b : {y : V // y ≠ x} => G.Adj a.val b.val)
    (fun _ _ h => G.adj_symm h) r, fun a b => a.trans b⟩

noncomputable def componentsAfter (x : V) := Nat.card (Quotient (G.withoutVertex x))

def CutVertex (x : V) := G.components < G.componentsAfter x

def ConnectedVertex (x : V) := ¬G.CutVertex x

def Block := G.Connected ∧ ∀ x, G.ConnectedVertex x

def IsBlock (B : Subgraph G.Inc) :=
  (G.restrict B).Block ∧
  ∀ H : Subgraph G.Inc, (G.restrict H).Block → B.verts ⊆ H.verts → B.edges ⊆ H.edges →
    H.verts ⊆ B.verts ∧ H.edges ⊆ B.edges

abbrev BlockNode := {x : V // G.CutVertex x} ⊕ {B : Subgraph G.Inc // G.IsBlock B}

def blockAdj : G.BlockNode → G.BlockNode → Prop
  | .inl x, .inr B | .inr B, .inl x => x.val ∈ B.val.verts
  | _, _ => False

def blockGraph : SimpleGraph G.BlockNode where
  Adj := G.blockAdj
  symm := by intro a b; cases a <;> cases b <;> exact id
  loopless := ⟨by intro a; cases a <;> exact id⟩

theorem blockGraph_bipartite : G.blockGraph.IsBipartite := by
  let c : G.BlockNode → Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1)
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro a b hab
  cases a <;> cases b <;> first | exact False.elim hab | simp [c]

theorem connected_after_iff (h : G.Connected) (x : V) (ne : ∃ y, y ≠ x) [Finite V] :
    G.ConnectedVertex x ↔ ∀ u v, (G.withoutVertex x).r u v := by
  obtain ⟨y,hy⟩ := ne
  have n : Nonempty {u : V // u ≠ x} := ⟨⟨y,hy⟩⟩
  have q : Nonempty (Quotient (G.withoutVertex x)) := n.map (Quotient.mk _)
  have pos : 0 < G.componentsAfter x := Nat.card_pos
  rw [ConnectedVertex,CutVertex,G.connected_iff_one.mp h,
    ← quotient_one (G.withoutVertex x) n]
  change ¬1 < G.componentsAfter x ↔ G.componentsAfter x = 1
  omega

end Xu.UGraph
