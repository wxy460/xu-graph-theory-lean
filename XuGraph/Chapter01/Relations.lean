import XuGraph.Chapter01.Graphs
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic

namespace Xu

variable {V W E : Type*}

structure LooplessRel (V : Type*) where
  adj : V → V → Prop
  irrefl : ∀ x, ¬adj x x

namespace LooplessRel

variable (G : LooplessRel V) (H : LooplessRel W)

def IsIso (f : V ≃ W) := ∀ x y, G.adj x y ↔ H.adj (f x) (f y)

def Isomorphic := ∃ f : V ≃ W, G.IsIso H f

def complement : LooplessRel V where
  adj x y := x ≠ y ∧ ¬G.adj x y
  irrefl _ h := h.1 rfl

theorem complement_map (f : V ≃ W) :
    G.complement.IsIso H.complement f ↔ G.IsIso H f := by
  constructor
  · intro h x y
    by_cases eq : x = y
    · subst y
      simp [G.irrefl, H.irrefl]
    · simpa [complement, eq] using not_congr (h x y)
  · intro h x y
    simp [complement, h x y]

theorem complement_iso :
    G.Isomorphic H ↔ G.complement.Isomorphic H.complement :=
  exists_congr fun f => (G.complement_map H f).symm

def automorphisms := {f : Equiv.Perm V | G.IsIso G f}

theorem complement_aut : G.automorphisms = G.complement.automorphisms :=
  Set.ext fun f => (G.complement_map G f).symm

def VertexTransitive := ∀ x y, ∃ f ∈ G.automorphisms, f x = y

end LooplessRel

namespace DGraph

variable (D : DGraph V E)

def Reaches (x y : V) : Prop := Relation.ReflTransGen D.Arc x y

def Strong : Prop := ∀ x y, D.Reaches x y

def Connected : Prop := ∀ x y, Relation.ReflTransGen D.Adj x y

def Leaves (S : Set V) (a : E) := D.tail a ∈ S ∧ D.head a ∉ S

def Enters (S : Set V) (a : E) := D.tail a ∉ S ∧ D.head a ∈ S

def outCut (S : Set V) : Set E := {a | D.Leaves S a}

def inCut (S : Set V) : Set E := {a | D.Enters S a}

theorem reach_iff_cut (x y : V) :
    D.Reaches x y ↔ ∀ S : Set V, x ∈ S → y ∉ S → (D.outCut S).Nonempty := by
  constructor
  · intro path S hx hy
    by_contra bad
    apply hy
    clear hy
    induction path with
    | refl => exact hx
    | @tail u v _ step ih =>
      obtain ⟨a, ha⟩ := step
      by_contra hv
      apply bad
      exact ⟨a, by simpa [DGraph.tail, ha] using ih,
        by simpa [DGraph.head, ha] using hv⟩
  · intro cut
    by_contra hy
    obtain ⟨a, start, stop⟩ := cut {z | D.Reaches x z} .refl hy
    exact stop (Relation.ReflTransGen.tail start ⟨a, rfl⟩)

theorem strong_iff_cut :
    D.Strong ↔ ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → (D.outCut S).Nonempty := by
  constructor
  · rintro h S ⟨x, hx⟩ ⟨y, hy⟩
    exact (D.reach_iff_cut x y).mp (h x y) S hx hy
  · intro h x y
    exact (D.reach_iff_cut x y).mpr fun S hx hy => h S ⟨x,hx⟩ ⟨y,hy⟩

def reverse : DGraph V E := ⟨D.vertices, fun a => (D.ends a).swap⟩

def line [Nonempty E] : DGraph E {p : E × E // D.head p.1 = D.tail p.2} :=
  ⟨inferInstance, fun p => p.val⟩

def adjMatrix [Fintype E] [DecidableEq V] : Matrix V V ℕ :=
  Matrix.of fun x y => ∑ e, if D.ends e = (x, y) then 1 else 0

def incidence [DecidableEq V] : Matrix V E ℤ :=
  Matrix.of fun x a => (if D.tail a = x then 1 else 0) - (if D.head a = x then 1 else 0)

theorem incidence_sum [Fintype V] [DecidableEq V] (a : E) :
    ∑ x, D.incidence x a = 0 := by
  simp [incidence, Finset.sum_sub_distrib]

end DGraph

namespace UGraph

variable (G : UGraph V E)

def Connected := ∀ x y, Relation.ReflTransGen G.Adj x y

def adjMatrix [Fintype E] [DecidableEq V] : Matrix V V ℕ :=
  Matrix.of fun x y => ∑ e, if G.ends e = s(x, y) then (if x = y then 2 else 1) else 0

def incidence [DecidableEq V] : Matrix V E ℕ :=
  Matrix.of fun x e => if x ∈ G.ends e then 1 else 0

theorem adjMatrix_symm [Fintype E] [DecidableEq V] (x y : V) :
    G.adjMatrix x y = G.adjMatrix y x := by
  simp only [adjMatrix, Matrix.of_apply]
  rw [(show s(x, y) = s(y, x) from Sym2.eq_swap)]
  by_cases h : x = y
  · subst y; rfl
  · simp [h, Ne.symm h]

end UGraph

end Xu
