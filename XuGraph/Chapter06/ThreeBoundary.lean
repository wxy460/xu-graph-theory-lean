import XuGraph.Chapter06.ThreeIndexed

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

open ModThree DGraph.Six

variable [Fintype V] [Fintype E]

namespace DGraph

theorem prescribed_three [DecidableEq V] (D : DGraph V E)
    (b : V → ZMod 3) (m : ∑ x, b x = 0)
    (t : ∀ A : Finset V, Piece univ A →
      4 + gap (phase #(D.underlying.cutFin A) + inject (∑ x ∈ A, b x)) ≤ #(D.underlying.cutFin A)) :
    ∃ p : E → ZMod 3, bd D p = b ∧ ∀ i, p i ≠ 0 := by
  have a : Within (pack D.underlying univ) univ := fun _ _ _ => ⟨mem_univ _,mem_univ _⟩
  obtain ⟨T,f,u⟩ := prescribed a b m (by intro A s; rw [packed_width]; exact t A s)
  obtain ⟨p,g,r⟩ := label f
  exact ⟨p,funext fun x => (r x).trans (u x (mem_univ _)),fun i => g i (mem_univ _)⟩

theorem cut_at_least (h : G.KEdgeConnected k) {A : Finset V} (j : Piece univ A) :
    k ≤ #(G.cutFin A) := by
  obtain ⟨x,_,i⟩ := not_subset.mp j.2.2
  exact le_trans h (G.edge_le (S := ↑A) j.2.1 ⟨x,i⟩)

theorem six_boundary [DecidableEq V] (h : D.underlying.KEdgeConnected 6)
    (b : V → ZMod 3) (m : ∑ x, b x = 0) :
    ∃ p : E → ZMod 3, bd D p = b ∧ ∀ i, p i ≠ 0 := by
  apply D.prescribed_three b m
  intro A j
  exact dense _ _ (phase_gap _ _) (cut_at_least h j)

theorem three_cast [DecidableEq V] {p : E → ZMod 3} (z : bd D p = 0) (n : ∀ e, p e ≠ 0) :
    ∃ f, D.NZFlow 3 f := by
  obtain ⟨f,g,w⟩ := Six.cast p z
  exact ⟨f,g,fun e k => n e (by rw [← w,k,Int.cast_zero])⟩

theorem three_from_six (h : D.underlying.KEdgeConnected 6) : ∃ f, D.NZFlow 3 f := by
  classical
  obtain ⟨p,a,c⟩ := six_boundary h 0 (by simp)
  exact three_cast a c

theorem three_of_cuts (h : ∀ A : Finset V, Piece univ A →
    4 ≤ #(D.underlying.cutFin A) ∧ #(D.underlying.cutFin A) ≠ 5) : ∃ f, D.NZFlow 3 f := by
  classical
  apply Exists.elim (D.prescribed_three 0 (by simp) _)
  · exact fun _ v => three_cast v.1 v.2
  intro A j
  obtain ⟨a,c⟩ := h A j
  simp only [Pi.zero_apply,sum_const_zero,map_zero,add_zero,phase_mod]
  split
  · simpa only [gap_zero,add_zero]
  rw [show gap 3 = 3 by decide]
  omega

end DGraph

namespace UGraph

theorem KEdgeConnected.three_from_six (h : G.KEdgeConnected 6) : G.HasNZFlow 3 := by
  have q := G.orient_valid (fun _ => false)
  exact ⟨_,q,DGraph.three_from_six (by rw [show (G.orient _).underlying = G from q];exact h)⟩

theorem KEdgeConnected.three_from_eight (h : G.KEdgeConnected 8) : G.HasNZFlow 3 :=
  KEdgeConnected.three_from_six (le_trans (by decide : 6 ≤ 8) h)

theorem KEdgeConnected.three_without_five (h : G.KEdgeConnected 4)
    (n : ∀ S : Set V, #(G.cutFin S) ≠ 5) : G.HasNZFlow 3 := by
  have q := G.orient_valid (fun _ => false)
  refine ⟨_,q,DGraph.three_of_cuts ?_⟩
  rw [show (G.orient _).underlying = G from q]
  exact fun A k => ⟨DGraph.cut_at_least h k,n _⟩

theorem KEdgeConnected.orient_three [DecidableEq V] (h : G.KEdgeConnected 6)
    (b : V → ZMod 3) (m : ∑ x, b x = 0) :
    ∃ D : DGraph V E, G.IsOrientation D ∧ ∀ x, (D.outDegree x : ZMod 3) - D.inDegree x = b x := by
  classical
  let D := G.orient fun _ => false
  have q : D.underlying = G := G.orient_valid _
  obtain ⟨p,e,n⟩ := DGraph.six_boundary (D := D) (q.symm ▸ h) b m
  let A := univ.filter fun i => p i = -1
  let H := D.reverseEdges A
  refine ⟨H,(D.same_graph A).trans q,fun x => ?_⟩
  have t : (H.outDegree x : ZMod 3) - H.inDegree x = bd H (fun _ => (1 : ZMod 3)) x := by
    simp [DGraph.outDegree,DGraph.inDegree,bd,pulse,sum_sub_distrib]
  rw [t,← e]
  apply sum_congr rfl
  intro i _
  have v : p i = 1 ∨ p i = -1 := (by decide : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1) _ (n i)
  rcases v with j|j
  · have a : i ∉ A := by simp [A,j,show (1 : ZMod 3) ≠ -1 by decide]
    simp [H,DGraph.reverseEdges,DGraph.tail,DGraph.head,a,j]
  have a : i ∈ A := by simp [A,j]
  have c : H.tail i = D.head i := by simp [H,DGraph.reverseEdges,DGraph.tail,DGraph.head,a]
  have d : H.head i = D.tail i := by simp [H,DGraph.reverseEdges,DGraph.tail,DGraph.head,a]
  rw [c,d,j]
  unfold pulse
  split <;> split <;> simp [sub_eq_add_neg,add_comm]

end UGraph

end
end Xu
