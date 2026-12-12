import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum

namespace Xu

@[ext] structure DGraph (V E : Type*) where
  vertices : Nonempty V
  ends : E → V × V

@[ext] structure UGraph (V E : Type*) where
  vertices : Nonempty V
  ends : E → Sym2 V

variable {V E W F : Type*}

namespace DGraph

variable (D : DGraph V E)

def tail (a : E) : V := (D.ends a).1

def head (a : E) : V := (D.ends a).2

def Inc (a : E) (x : V) : Prop := D.tail a = x ∨ D.head a = x

def Arc (x y : V) : Prop := ∃ a, D.ends a = (x, y)

def Adj (x y : V) : Prop := D.Arc x y ∨ D.Arc y x

def EdgeAdj (a b : E) : Prop := a ≠ b ∧ ∃ x, D.Inc a x ∧ D.Inc b x

def Loop (a : E) : Prop := D.tail a = D.head a

def Parallel (a b : E) : Prop := a ≠ b ∧ D.ends a = D.ends b

def Opposite (a b : E) : Prop := a ≠ b ∧ D.ends a = (D.ends b).swap

def Multigraph : Prop := ∃ a b, D.Parallel a b

def Simple : Prop := (∀ a, ¬D.Loop a) ∧ Function.Injective D.ends

def underlying : UGraph V E := ⟨D.vertices, fun a => s(D.tail a, D.head a)⟩

def order [Fintype V] (_ : DGraph V E) := Fintype.card V

def size [Fintype E] (_ : DGraph V E) := Fintype.card E

def Edgeless (_ : DGraph V E) : Prop := IsEmpty E

def Trivial : Prop := D.Simple ∧ Subsingleton V

def FiniteGraph (_ : DGraph V E) : Prop := Finite V ∧ Finite E

structure Iso (H : DGraph W F) where
  vertex : V ≃ W
  edge : E ≃ F
  map_ends : ∀ a, H.ends (edge a) = (vertex (D.tail a), vertex (D.head a))

def Isomorphic (H : DGraph W F) := Nonempty (D.Iso H)

def associated : UGraph (V ⊕ V) E :=
  ⟨D.vertices.map Sum.inl, fun a => s(Sum.inl (D.tail a), Sum.inr (D.head a))⟩

end DGraph

namespace UGraph

variable (G : UGraph V E)

def Inc (e : E) (x : V) : Prop := x ∈ G.ends e

def Adj (x y : V) : Prop := ∃ e, G.ends e = s(x, y)

def EdgeAdj (e f : E) : Prop := e ≠ f ∧ ∃ x, G.Inc e x ∧ G.Inc f x

def Loop (e : E) : Prop := (G.ends e).IsDiag

def Parallel (e f : E) : Prop := e ≠ f ∧ G.ends e = G.ends f

def Multigraph : Prop := ∃ e f, G.Parallel e f

def Simple : Prop := (∀ e, ¬G.Loop e) ∧ Function.Injective G.ends

def order [Fintype V] (_ : UGraph V E) := Fintype.card V

def size [Fintype E] (_ : UGraph V E) := Fintype.card E

def Edgeless (_ : UGraph V E) : Prop := IsEmpty E

def Trivial : Prop := G.Simple ∧ Subsingleton V

def FiniteGraph (_ : UGraph V E) : Prop := Finite V ∧ Finite E

def IsOrientation (D : DGraph V E) : Prop := D.underlying = G

noncomputable def symmetric : DGraph V (E × Bool) :=
  ⟨G.vertices, fun ⟨e, b⟩ => if b then (G.ends e).out.swap else (G.ends e).out⟩

theorem symmetric_ends (e : E) (b : Bool) :
    G.symmetric.underlying.ends (e, b) = G.ends e := by
  cases b
  · exact (G.ends e).out_eq
  · exact (Sym2.eq_swap ..).trans (G.ends e).out_eq

structure Iso (H : UGraph W F) where
  vertex : V ≃ W
  edge : E ≃ F
  map_ends : ∀ e, H.ends (edge e) = (G.ends e).map vertex

def Isomorphic (H : UGraph W F) := Nonempty (G.Iso H)

theorem adj_symm {x y : V} (h : G.Adj x y) : G.Adj y x := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, he.trans (Sym2.eq_swap ..)⟩

def toSimpleGraph (h : G.Simple) : SimpleGraph V where
  Adj := G.Adj
  symm := fun _ _ => G.adj_symm
  loopless := ⟨by
    rintro x ⟨e, he⟩
    apply h.1 e
    unfold Loop
    rw [he]
    rfl⟩

theorem toSimpleGraph_adj (h : G.Simple) (x y : V) :
    (G.toSimpleGraph h).Adj x y ↔ ∃ e, G.ends e = s(x, y) := Iff.rfl

def Bipartition (part : V → Bool) : Prop :=
  Function.Surjective part ∧ ∀ x y, G.Adj x y → part x ≠ part y

def Bipartite : Prop := ∃ part, G.Bipartition part

def Complete : Prop := G.Simple ∧ ∀ x y, x ≠ y → G.Adj x y

end UGraph

namespace DGraph

variable (D : DGraph V E)

theorem associated_counts [Fintype V] [Fintype E] :
    D.associated.order = 2 * D.order ∧ D.associated.size = D.size := by
  simp [UGraph.order, UGraph.size, order, size, Nat.two_mul]

def Complete : Prop := D.Simple ∧ ∀ x y, x ≠ y → D.Arc x y

def Tournament : Prop := D.underlying.Complete

end DGraph

end Xu
