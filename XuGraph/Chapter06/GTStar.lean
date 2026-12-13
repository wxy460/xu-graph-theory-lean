import XuGraph.Chapter06.GTSquare
import XuGraph.Chapter06.GTMerge
import XuGraph.Chapter03.OuterPairs
import XuGraph.Chapter03.Apex

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {a b c d x y u v : V}

namespace Representation
open Cluster
variable {R : G.PlaneGraph} {U : R.Face} {F : Type*} {H : UGraph (Option V) F}

theorem lifted_disjoint (e : H.Adj (some a) (some u)) (f : H.Adj (some b) (some v))
    (k : a ≠ b) (l : a ≠ v) (m : u ≠ b) (n : u ≠ v) :
    Disjoint (edge e).carrier (edge f).carrier := by
  apply disjoint_left.mpr
  rintro z (rfl|rfl) (h|h)
  · exact k (Option.some.inj h)
  · exact l (Option.some.inj h)
  · exact m (Option.some.inj h)
  exact n (Option.some.inj h)

theorem linked_center (e : H.Adj (some a) (some u)) (h : H.Adj none (some a)) :
    (one H none).linked (edge e) := by
  refine ⟨disjoint_singleton_left.mpr ?_,none,rfl,some a,.inl rfl,h⟩
  rintro (h|h) <;> contradiction

theorem SquareOn.sides (q : R.SquareOn U a b c d) (t : G.NoTriangle)
    (j : ∀ {x y}, G.Adj x y → H.Adj (some x) (some y))
    (au : G.Adj a u) (bv : G.Adj b v)
    (ux : G.Adj u x) (xc : G.Adj x c) (vy : G.Adj v y) (yd : G.Adj y d) :
    (edge (j au)).linked (edge (j bv)) := by
  refine ⟨lifted_disjoint _ _ ?_ ?_ ?_ ?_,some a,.inl rfl,some b,.inl rfl,j q.ab⟩
  · rintro rfl
    exact t.irrefl _ q.ab
  · rintro rfl
    exact t _ _ _ vy (G.adj_symm q.da) yd
  · rintro rfl
    exact t _ _ _ ux q.bc xc
  rintro rfl
  exact t _ _ _ q.ab au bv

theorem SquareOn.across (q : R.SquareOn U a b c d) (t : G.NoTriangle)
    (j : ∀ {x y}, G.Adj x y → H.Adj (some x) (some y))
    (au : G.Adj a u) (cx : G.Adj c x) (ux : G.Adj u x) :
    (edge (j au)).linked (edge (j cx)) := by
  have z := t b a c (G.adj_symm q.ab) q.bc
  refine ⟨lifted_disjoint _ _ q.ac ?_ ?_ ?_,some u,.inr rfl,some x,.inr rfl,j ux⟩
  · rintro rfl
    exact z (G.adj_symm cx)
  · rintro rfl
    exact z au
  rintro rfl
  exact t.irrefl _ ux

theorem SquareOn.free [Finite V] [Finite E] (q : R.SquareOn U a b c d)
    (h : R.Accessible) (t : G.NoTriangle) : ¬ G.threeSteps a c ∨ ¬ G.threeSteps b d := by
  by_contra! z
  obtain ⟨⟨u,x,au,ux,xc⟩,⟨v,y,bv,vy,yd⟩⟩ := z
  obtain ⟨F,H,f,p,g,w⟩ := (h.marked (U := U)).full_star none
  have j : ∀ {s r}, G.Adj s r → H.Adj (some s) (some r) := by
    rintro s r ⟨e,m⟩
    exact g _ _ ⟨e,congrArg (Sym2.map some) m⟩
  have l : ∀ {s}, R.touches U s → H.Adj none (some s) :=
    fun {_} i => w _ (by simp) (mark_share i)
  have cx := G.adj_symm xc
  have dy := G.adj_symm yd
  apply p.no_wagner.1
  exact five (linked_center (j au) (l q.ta)) (linked_center (j bv) (l q.tb))
    (linked_center (j cx) (l q.tc)) (linked_center (j dy) (l q.td))
    (q.sides t j au bv ux xc vy yd)
    (q.across t j au cx ux)
    (q.next.next.next.sides t j dy au (G.adj_symm vy) (G.adj_symm bv) ux xc).symm
    (q.next.sides t j bv cx vy yd (G.adj_symm ux) (G.adj_symm au))
    (q.next.across t j bv dy vy)
    (q.next.next.sides t j cx dy (G.adj_symm ux) (G.adj_symm au) (G.adj_symm vy) (G.adj_symm bv))

end Representation

end Xu.UGraph
