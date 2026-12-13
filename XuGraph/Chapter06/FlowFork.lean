import XuGraph.Chapter06.FlowCuts
import XuGraph.Chapter04.PairedFlow
import XuGraph.Chapter01.EulerEndpoints
import XuGraph.Chapter01.OddCycleCounts

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}

def forkGraph (D : DGraph V E) (I : Finset E) (x y : V) :=
  (D.underlying.onEdges I).addEdge x y

def Fork (D : DGraph V E) (I : Finset E) (u x y : V) :=
  ∃ P ⊆ I, ∃ Q ⊆ I, Disjoint P Q ∧
    (Link D P u x ∨ Link D P u y) ∧ (Link D Q u x ∨ Link D Q u y)

theorem fork_set (p : (forkGraph D I x y).Walk u x) :
    ∃ P ⊆ I, (Link D P u x ∨ Link D P u y) ∧
      ∀ a : I, a.val ∈ P → some a ∈ p.edges := by
  classical
  let P := I.attach.filter (fun a => some a ∈ p.edges)
  refine ⟨P.image Subtype.val,?_,?_,?_⟩
  · intro i m
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    exact a.property
  · let S := comp D (P.image Subtype.val) u
    by_contra! h
    obtain ⟨e,l,a,i,b,j,r⟩ := p.leave (S := S) mem_comp h.1
    have c : e ∈ (forkGraph D I x y).cut S := ⟨a,i,b,j,r⟩
    cases e with
    | none =>
      exact ((forkGraph D I x y).sides (x := x) (y := y) rfl |>.mp c) (iff_of_false h.1 h.2)
    | some a =>
      have m : a.val ∈ P.image Subtype.val :=
        mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_attach _ _,l⟩,rfl⟩
      exact ((forkGraph D I x y).sides (x := D.tail a.val) (y := D.head a.val) rfl |>.mp c)
        (closed_comp _ m)
  intro a t
  obtain ⟨b,h,e⟩ := mem_image.mp t
  have eq : b = a := Subtype.ext e
  subst b
  exact (mem_filter.mp h).2

theorem fork [Fintype V] (n : u ≠ x) (l : Link D I x y)
    (h : ∀ S : Set V, u ∈ S → x ∉ S → y ∉ S →
      ∃ i ∈ I, Cross D S i ∧ ∃ j ∈ I, Cross D S j ∧ j ≠ i) : Fork D I u x y := by
  let G := forkGraph D I x y
  have cut : ∀ S : Set V, u ∈ S → x ∉ S → 2 ≤ (G.cutFin S).card := by
    intro S a b
    have real (e : E) (m : e ∈ I) (z : Cross D S e) :
        some (⟨e,m⟩ : I) ∈ G.cutFin S :=
      (G.mem_cutFin).mpr ((G.sides (x := D.tail e) (y := D.head e) rfl).mpr z)
    by_contra! k
    have one := card_le_one.mp (show (G.cutFin S).card ≤ 1 by omega)
    by_cases t : y ∈ S
    · have v : none ∈ G.cutFin S :=
        G.mem_cutFin.mpr ((G.sides (x := x) (y := y) rfl).mpr fun e => b (e.mpr t))
      apply b
      refine l.symm S ?_ t
      intro e m
      by_contra s
      cases one _ v _ (real e m s)
    obtain ⟨i,m,r,j,p,c,d⟩ := h S a b t
    exact d (congrArg Subtype.val (Option.some.inj (one _ (real j p c) _ (real i m r))))
  have a := (G.eta_iff n 2).mpr cut
  rw [G.edge_menger n] at a
  obtain ⟨L,e,m,p⟩ := (G.edge_realize n).mono a
  obtain ⟨r,s,rfl⟩ := List.length_eq_two.mp e
  have lrs := (List.pairwise_cons.mp ((Chain.edge_family _ p).mp m)).1 s (by simp)
  obtain ⟨P,b,c,t⟩ := fork_set (D := D) (I := I) (x := x) (y := y) r
  obtain ⟨Q,f,g,w⟩ := fork_set (D := D) (I := I) (x := x) (y := y) s
  refine ⟨P,b,Q,f,disjoint_left.mpr ?_,c,g⟩
  intro i v k
  exact lrs (t ⟨i,b v⟩ v) (w ⟨i,b v⟩ k)

end DGraph.Six

end
end Xu
