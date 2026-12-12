import Mathlib.Combinatorics.SimpleGraph.Maps
import XuGraph.Chapter01.Relations
import Mathlib.Data.Fintype.Prod

namespace Xu
variable {V E W F : Type*}

structure Subgraph (inc : E → V → Prop) where
  verts : Set V
  edges : Set E
  nonempty : verts.Nonempty
  closed : ∀ ⦃e x⦄, e ∈ edges → inc e x → x ∈ verts

namespace Subgraph
variable {inc : E → V → Prop} (H K : Subgraph inc)

def Spanning := H.verts = Set.univ
def Proper := H.verts ≠ Set.univ ∨ H.edges ≠ Set.univ
def VertexDisjoint := Disjoint H.verts K.verts
def EdgeDisjoint := Disjoint H.edges K.edges

def induced (inc : E → V → Prop) (S : Set V) (h : S.Nonempty) : Subgraph inc where
  verts := S
  edges := {e | ∀ x, inc e x → x ∈ S}
  nonempty := h
  closed := fun _ _ e hx => e _ hx

def edgeInduced (inc : E → V → Prop) (B : Set E) (h : B.Nonempty)
    (hasEnd : ∀ e, ∃ x, inc e x) : Subgraph inc where
  verts := {x | ∃ e ∈ B, inc e x}
  edges := B
  nonempty := by
    obtain ⟨e, he⟩ := h
    obtain ⟨x, hx⟩ := hasEnd e
    exact ⟨x, e, he, hx⟩
  closed := fun e _ he hx => ⟨e, he, hx⟩

def deleteVertices (inc : E → V → Prop) (S : Set V) (h : Sᶜ.Nonempty) :=
  induced inc Sᶜ h

def deleteEdges (inc : E → V → Prop) (B : Set E) (h : Nonempty V) : Subgraph inc where
  verts := Set.univ
  edges := Bᶜ
  nonempty := Set.univ_nonempty
  closed := fun _ _ _ _ => Set.mem_univ _

def union : Subgraph inc where
  verts := H.verts ∪ K.verts
  edges := H.edges ∪ K.edges
  nonempty := H.nonempty.mono Set.subset_union_left
  closed := by
    intro e x he hx
    exact he.imp (fun h => H.closed h hx) (fun h => K.closed h hx)

def inter (h : (H.verts ∩ K.verts).Nonempty) : Subgraph inc where
  verts := H.verts ∩ K.verts
  edges := H.edges ∩ K.edges
  nonempty := h
  closed := fun _ _ he hx => ⟨H.closed he.1 hx, K.closed he.2 hx⟩

end Subgraph

namespace DGraph
variable (D : DGraph V E)

def restrict (H : Subgraph D.Inc) : DGraph H.verts H.edges where
  vertices := H.nonempty.to_subtype
  ends e := (⟨D.tail e, H.closed e.property (Or.inl rfl)⟩,
    ⟨D.head e, H.closed e.property (Or.inr rfl)⟩)

theorem restrict_ends (H : Subgraph D.Inc) (e : H.edges) :
    ((D.restrict H).ends e).map Subtype.val Subtype.val = D.ends e := rfl

def between (S T : Set V) : Set E := {e | D.tail e ∈ S ∧ D.head e ∈ T}
def across (S T : Set V) : Set E := D.between S T ∪ D.between T S
def outNeighbors (S : Set V) : Set V := D.head '' D.outCut S
def inNeighbors (S : Set V) : Set V := D.tail '' D.inCut S

end DGraph

namespace UGraph
variable (G : UGraph V E)

noncomputable def restrict (H : Subgraph G.Inc) : UGraph H.verts H.edges where
  vertices := H.nonempty.to_subtype
  ends e := s(⟨(G.ends e).out.1, H.closed e.property (G.ends e).out_fst_mem⟩,
    ⟨(G.ends e).out.2, H.closed e.property (G.ends e).out_snd_mem⟩)

theorem restrict_ends (H : Subgraph G.Inc) (e : H.edges) :
    ((G.restrict H).ends e).map Subtype.val = G.ends e := (G.ends e).out_eq

def between (S T : Set V) : Set E := {e | ∃ x ∈ S, ∃ y ∈ T, G.ends e = s(x, y)}
def cut (S : Set V) : Set E := G.between S Sᶜ
def neighbors (S : Set V) : Set V := {y | y ∉ S ∧ ∃ x ∈ S, G.Adj x y}

def join (H : UGraph W F) : UGraph (V ⊕ W) ((E ⊕ F) ⊕ (V × W)) where
  vertices := G.vertices.map Sum.inl
  ends
    | .inl (.inl e) => (G.ends e).map Sum.inl
    | .inl (.inr f) => (H.ends f).map Sum.inr
    | .inr (x,y) => s(.inl x, .inr y)

theorem join_counts [Fintype V] [Fintype W] [Fintype E] [Fintype F] (H : UGraph W F) :
    (G.join H).order = G.order + H.order ∧
    (G.join H).size = G.size + H.size + G.order * H.order := by
  simp [size, order]

def emptyGraph (V : Type*) [Nonempty V] : UGraph V Empty := ⟨inferInstance, Empty.elim⟩

def completeBipartite (V W : Type*) [Nonempty V] [Nonempty W] : UGraph (V ⊕ W) (V × W) :=
  ⟨inferInstance, fun e => s(.inl e.1, .inr e.2)⟩

def joinEmptyIso (V W : Type*) [Nonempty V] [Nonempty W] :
    ((emptyGraph V).join (emptyGraph W)).Iso (completeBipartite V W) where
  vertex := Equiv.refl _
  edge :=
    { toFun := fun
        | .inl (.inl e) => nomatch e
        | .inl (.inr e) => nomatch e
        | .inr p => p
      invFun := Sum.inr
      left_inv := by rintro ((e | e) | p) <;> first | cases e | rfl
      right_inv := fun _ => rfl }
  map_ends := by
    rintro ((e | e) | p)
    · cases e
    · cases e
    · rfl

end UGraph

section
variable [DecidableEq V]

def merge (x y : V) (h : x ≠ y) (v : V) : {u : V // u ≠ y} :=
  if hv : v = y then ⟨x, h⟩ else ⟨v, hv⟩

def LooplessRel.contract (R : LooplessRel V) (x y : V) (edge : R.adj x y) :
    LooplessRel {v : V // v ≠ y} :=
  let f := merge x y (by rintro rfl; exact R.irrefl x edge)
  ⟨fun u v => u ≠ v ∧ ∃ a b, R.adj a b ∧ f a = u ∧ f b = v, fun _ h => h.1 rfl⟩

def contract (G : SimpleGraph V) (x y : V) (edge : G.Adj x y) :
    SimpleGraph {v : V // v ≠ y} := G.map (merge x y edge.ne)

theorem contract_adj (G : SimpleGraph V) (x y : V) (edge : G.Adj x y)
    (u v : {w : V // w ≠ y}) : (contract G x y edge).Adj u v ↔
    u ≠ v ∧ ∃ a b, G.Adj a b ∧ merge x y edge.ne a = u ∧ merge x y edge.ne b = v :=
  SimpleGraph.map_adj' _ _ _ _

end
end Xu
