import XuGraph.Chapter06.TotalColor
import XuGraph.Chapter01.Topological

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

structure ComplementStars (G : UGraph V E) (I : Type*) where
  leaf : I → V
  center : I → V
  distinct : Function.Injective leaf
  disjoint : ∀ i j, leaf i ≠ center j
  missing : ∀ i, ¬ G.Adj (leaf i) (center i)
  cover : ∀ v, ∃ i, v = leaf i ∨ v = center i

theorem complement_stars [Finite V] (a : ∀ x, ∃ y, x ≠ y ∧ ¬G.Adj x y) :
    ∃ S : Set (V × V), Nonempty (G.ComplementStars S) := by
  let touch (p : V × V) (x : V) := x = p.1 ∨ x = p.2
  let D := {p : V × V | p.1 ≠ p.2 ∧ ¬G.Adj p.1 p.2}
  let P := {S : Set (V × V) | S ⊆ D ∧ ∀ x, ∃ p ∈ S, touch p x}
  have n : P.Nonempty := by
    refine ⟨D,Subset.rfl,fun x => ?_⟩
    obtain ⟨y,h⟩ := a x
    exact ⟨(x,y),h,.inl rfl⟩
  obtain ⟨S,u,w⟩ := (toFinite P).exists_minimal n
  have private_point (i : S) :
      ∃ x, touch i.val x ∧ ∀ j : S, touch j.val x → i = j := by
    by_contra! bad
    have m : S \ {i.val} ∈ P := by
      refine ⟨fun _ h => u.1 h.1,fun x => ?_⟩
      obtain ⟨p,hp,t⟩ := u.2 x
      by_cases b : p = i.val
      · subst p
        obtain ⟨j,h,k⟩ := bad x t
        exact ⟨j.val,⟨j.property,fun z => k (Subtype.ext (Eq.symm z))⟩,h⟩
      exact ⟨p,⟨hp,b⟩,t⟩
    exact (w m diff_subset i.property).2 rfl
  choose l d g using private_point
  let r (i : S) := if l i = i.val.1 then i.val.2 else i.val.1
  have ends (i : S) : (l i = i.val.1 ∧ r i = i.val.2) ∨ (l i = i.val.2 ∧ r i = i.val.1) := by
    unfold r
    split
    · exact .inl ⟨by assumption,rfl⟩
    exact .inr ⟨(d i).resolve_left (by assumption),rfl⟩
  refine ⟨S,⟨l,r,?_,?_,?_,?_⟩⟩
  · intro i j h
    exact g i j (h.symm ▸ d j)
  · intro i j h
    have b : touch j.val (l i) := by
      unfold touch
      have := ends j
      grind
    obtain rfl := g i j b
    have t := (u.1 i.property).1
    rcases ends i with ⟨e,f⟩|⟨e,f⟩ <;> grind
  · intro i
    have t := (u.1 i.property).2
    rcases ends i with ⟨e,f⟩|⟨e,f⟩
    · rwa [e,f]
    rw [e,f]
    exact fun h => t (G.adj_symm h)
  intro x
  obtain ⟨p,b,h⟩ := u.2 x
  refine ⟨⟨p,b⟩,?_⟩
  have := ends ⟨p,b⟩
  unfold touch at h
  grind

variable {I : Type*}

theorem ComplementStars.nonempty (s : G.ComplementStars I) : Nonempty I := by
  obtain ⟨v⟩ := G.vertices
  obtain ⟨i,_⟩ := s.cover v
  exact ⟨i⟩

theorem no_full_degree [Fintype V] [DecidableEq V] [Fintype E] (s : G.Simple)
    (t : G.maxDegree + 2 ≤ G.order) (x : V) : ∃ y, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! n
  have h : (G.toSimpleGraph s).neighborFinset x = Finset.univ.erase x := by
    ext y
    rw [SimpleGraph.mem_neighborFinset,Finset.mem_erase,and_iff_left (Finset.mem_univ _)]
    exact ⟨fun r => (Loopless.ne (G:=G) s.1 r).symm,fun a => n y a.symm⟩
  have d := G.degree_top x
  rw [G.simple_degree s,← SimpleGraph.card_neighborFinset_eq_degree,h,Finset.card_erase_of_mem
    (Finset.mem_univ _),Finset.card_univ] at d
  unfold order at t
  omega

end Xu.UGraph
