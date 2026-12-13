import XuGraph.Chapter06.ResidualFork

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}

theorem path_iff : Link D I x y ↔ ∃ p : (D.underlying.onEdges I).Walk x y, p.Path := by
  let G := D.underlying.onEdges I
  rw [G.path_iff_reach,G.reach_iff_cut]
  constructor
  · intro l S a n
    by_contra h
    apply n
    refine l _ ?_ a
    intro i m
    by_contra b
    exact h ⟨⟨i,m⟩,(G.sides (x := D.tail i) (y := D.head i) rfl).mpr b⟩
  intro h S b a
  by_contra n
  obtain ⟨e,c⟩ := h S a n
  exact ((G.sides (x := D.tail e.val) (y := D.head e.val) rfl).mp c) (b _ e.property)

theorem Tight.path (h : Tight D I x y) :
    ∃ p : (D.underlying.onEdges I).Walk x y, p.Path ∧ ∀ i : I, i ∈ p.edges := by
  classical
  obtain ⟨p,m⟩ := path_iff.mp h.1
  refine ⟨p,m,fun i => ?_⟩
  by_contra n
  apply notMem_erase i.val I
  refine h.2 (erase_subset _ _) ?_ i.property
  intro S a b
  by_contra c
  obtain ⟨j,e,u,o,v,q,f⟩ := p.leave b c
  have k : j.val ≠ i.val := fun z => n (Subtype.ext z ▸ e)
  have g : j.val ∈ D.underlying.cut S := ⟨u,o,v,q,f⟩
  exact ((D.underlying.sides (x := D.tail j.val) (y := D.head j.val) rfl).mp g)
    (a _ (mem_erase.mpr ⟨k,j.property⟩))

theorem retained_terminals [Fintype V] [Fintype E] [DecidableEq E] (m : Multiple D I)
    (w : ∃ u, Active D I U u) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ∃ P ⊆ I,
      (∃ p : (D.underlying.onEdges P).Walk x y, p.Path ∧ ∀ i : P, i ∈ p.edges) ∧
      ∀ u ∈ U, ∀ v ∈ U, Link D I u v → Link D (I \ P) u v := by
  obtain ⟨x,y,P,⟨a,b,d,s,_,_⟩,h,t⟩ := choose_path m w
  refine ⟨x,a,y,b,d,P,s,h.path,fun u l v r q => ?_⟩
  by_cases n : Link D I x u
  · exact (t _ l n).symm.trans (t _ r (n.trans q))
  intro S c e
  have j : Closed D I (S \ comp D I x) := by
    intro i g
    have k := closed_comp (x := x) (D := D) _ g
    by_cases p : i ∈ P
    · have z : D.tail i ∈ comp D I x := (h.link ⟨i,p,.inl rfl⟩).mono s
      exact iff_of_false (fun w => w.2 z) (fun w => w.2 (k.mp z))
    exact and_congr (c i (mem_sdiff.mpr ⟨g,p⟩)) (not_congr k)
  exact (q _ j ⟨e,n⟩).1

end DGraph.Six

end
end Xu
