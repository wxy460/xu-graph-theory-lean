import XuGraph.Chapter07.TransitiveExamples
import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.Extrema

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E}

def TailSet (D : DGraph V E) : Set V := {x | ∃ y, D.Arc x y}
def HeadSet (D : DGraph V E) : Set V := {x | ∃ y, D.Arc y x}

theorem endpoints_cover (h : ∀ x, ¬D.Bare x) : D.TailSet ∪ D.HeadSet = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  have a := h x
  rw [bare_iff] at a
  push Not at a
  obtain ⟨e,i|i⟩ := a
  · exact .inl ⟨D.head e,e,Prod.ext i rfl⟩
  exact .inr ⟨D.tail e,e,Prod.ext rfl i⟩

theorem EdgeTransitive.tails (t : D.EdgeTransitive) (i : x ∈ D.TailSet)
    (j : y ∈ D.TailSet) : PointSimilar D.Arc x y := by
  obtain ⟨_,a⟩ := i
  obtain ⟨_,b⟩ := j
  obtain ⟨p,u,_⟩ := t.map_arc a b
  exact ⟨p,u⟩

theorem EdgeTransitive.heads (t : D.EdgeTransitive) (i : x ∈ D.HeadSet)
    (j : y ∈ D.HeadSet) : PointSimilar D.Arc x y := by
  obtain ⟨_,a⟩ := i
  obtain ⟨_,b⟩ := j
  obtain ⟨p,_,v⟩ := t.map_arc a b
  exact ⟨p,v⟩

theorem EdgeTransitive.overlap (t : D.EdgeTransitive) (h : ∀ x, ¬D.Bare x)
    (i : (D.TailSet ∩ D.HeadSet).Nonempty) : D.VertexTransitive := by
  obtain ⟨z,r,s⟩ := i
  have a (u : V) : PointSimilar D.Arc u z := by
    have e : u ∈ D.TailSet ∪ D.HeadSet := (endpoints_cover h).symm ▸ Set.mem_univ u
    exact e.elim (fun k => t.tails k r) (fun k => t.heads k s)
  exact fun x y => (a x).trans (a y).symm

theorem EdgeTransitive.alternative (t : D.EdgeTransitive) (h : ∀ x, ¬D.Bare x) :
    D.VertexTransitive ∨ (Disjoint D.TailSet D.HeadSet ∧ D.Bipartite) := by
  by_cases a : (D.TailSet ∩ D.HeadSet).Nonempty
  · exact .inl (t.overlap h a)
  have d : Disjoint D.TailSet D.HeadSet := Set.disjoint_left.mpr fun _ i j => a ⟨_,i,j⟩
  let c (u : V) := decide (u ∈ D.TailSet)
  have f (u v : V) (e : D.Arc u v) : c u = true ∧ c v = false :=
    ⟨decide_eq_true (show u ∈ D.TailSet from ⟨v,e⟩),decide_eq_false
      (fun m => Set.disjoint_left.mp d m (show v ∈ D.HeadSet from ⟨u,e⟩))⟩
  refine .inr ⟨d,c,?_,fun _ _ => D.proper_underlying (f := c) (fun e u v b => ?_)⟩
  · obtain ⟨w⟩ := D.vertices
    have m := h w
    unfold Bare at m
    push Not at m
    obtain ⟨⟨e,_⟩,_⟩ := m
    obtain ⟨i,j⟩ := f (D.tail e) (D.head e) ⟨e,rfl⟩
    exact fun b => by cases b;exact ⟨_,j⟩;exact ⟨_,i⟩
  obtain ⟨i,j⟩ := f u v ⟨e,b⟩
  simp [i,j]

theorem EdgeTransitive.strong (t : D.EdgeTransitive) (h : D.Strong) :
    D.VertexTransitive := by
  intro u v
  by_cases a : u = v
  · subst v;exact PointSimilar.refl _
  apply t.tails
  · rcases (h u v).cases_head with k | ⟨w,b,_⟩
    · contradiction
    exact ⟨w,b⟩
  rcases (h v u).cases_head with k | ⟨w,b,_⟩
  · exact (a k.symm).elim
  exact ⟨w,b⟩

end DGraph

namespace UGraph

theorem EdgeTransitive.map_pair (t : G.EdgeTransitive) {u v : V} (a : G.Adj x y)
    (b : G.Adj u v) :
    ∃ p : G.pointGroup, (p.val x = u ∧ p.val y = v) ∨ (p.val x = v ∧ p.val y = u) := by
  obtain ⟨e,k⟩ := a
  obtain ⟨f,l⟩ := b
  obtain ⟨p,h⟩ := t e f
  rw [k,l,Sym2.map_mk] at h
  exact ⟨p,Sym2.eq_iff.mp h⟩

theorem EdgeTransitive.two_orbits (t : G.EdgeTransitive) (h : ∀ u, ¬G.Bare u)
    (a : G.Adj x y) : pointOrbit G.Adj x ∪ pointOrbit G.Adj y = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  have i := h u
  unfold Bare at i
  push Not at i
  obtain ⟨e,m⟩ := i
  obtain ⟨v,c⟩ := Sym2.mem_iff_exists.mp m
  obtain ⟨p,r|r⟩ := t.map_pair a (show G.Adj u v from ⟨e,c⟩)
  · exact .inl ⟨p,r.1⟩
  exact .inr ⟨p,r.2⟩

theorem EdgeTransitive.alternative (t : G.EdgeTransitive) (h : ∀ u, ¬G.Bare u) :
    G.VertexTransitive ∨ BiTransitive G.Adj ∧ G.Bipartite := by
  obtain ⟨w⟩ := G.vertices
  have i := h w
  unfold Bare at i
  push Not at i
  obtain ⟨e,m⟩ := i
  obtain ⟨y,c⟩ := Sym2.mem_iff_exists.mp m
  have a : G.Adj w y := ⟨e,c⟩
  have l := t.two_orbits h a
  by_cases r : PointSimilar G.Adj w y
  · left
    rw [← orbit_eq.mpr r,Set.union_self] at l
    have all (u : V) : PointSimilar G.Adj w u := Set.eq_univ_iff_forall.mp l u
    exact fun u v => (all u).symm.trans (all v)
  let f (u : V) := decide (PointSimilar G.Adj w u)
  have s (u : V) (j : PointSimilar G.Adj w u) : f u = true := decide_eq_true j
  have b (v : V) (j : PointSimilar G.Adj y v) : f v = false :=
    decide_eq_false (fun m => r (m.trans j.symm))
  refine .inr ⟨⟨w,y,r,l⟩,f,?_,fun u v z => ?_⟩
  · rintro (_|_)
    · exact ⟨y,b y (PointSimilar.refl _)⟩
    exact ⟨w,s w (PointSimilar.refl _)⟩
  obtain ⟨p,⟨i,j⟩|⟨i,j⟩⟩ := t.map_pair a z
  · simp [s u ⟨p,i⟩,b v ⟨p,j⟩]
  simp [s v ⟨p,i⟩,b u ⟨p,j⟩]

end UGraph

end
end Xu
