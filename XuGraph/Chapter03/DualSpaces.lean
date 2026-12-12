import XuGraph.Chapter03.GeometricDual

namespace Xu
open Finset
open scoped symmDiff
variable {V W E : Type*} {G : UGraph V E} {H : UGraph W E} {S T : Finset E}

theorem BinaryFamily.inclusion [DecidableEq E] {P Q : Finset E → Prop}
    (p : Closed P) (q : Closed Q) (b : Q ∅)
    (h : ∀ A, P A → A.Nonempty → ∃ B ⊆ A, B.Nonempty ∧ P B ∧ Q B) (s : P S) : Q S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases u : S.Nonempty
    · obtain ⟨B,l,⟨i,m⟩,a,t⟩ := h S s u
      have v : S ∆ B ⊂ S := by
        refine ⟨fun e y => ?_,fun r => ?_⟩
        · rw [mem_symmDiff] at y
          exact y.elim And.left (fun j => l j.1)
        have w := r (l m)
        simp [mem_symmDiff,m,l m] at w
      have r : (S ∆ B) ∆ B = S := by ext; simp only [mem_symmDiff];tauto
      exact r ▸ q (ih _ v (p s a)) t
    exact (not_nonempty_iff_eq_empty.mp u).symm ▸ b

namespace UGraph

theorem DualOn.even_cut [Fintype E] [DecidableEq V] (d : G.DualOn H) (S : Finset E) :
    G.EvenOn S ↔ H.CutEdges S := by
  classical
  constructor
  · apply BinaryFamily.inclusion G.evenOn_closed H.cuts_closed
    · exact ⟨∅,fun e => by simp [cut,between]⟩
    rintro A m ⟨e,i⟩
    obtain ⟨B,l,b,c⟩ := G.cycle_in_even m i
    exact ⟨B,l,⟨e,b⟩,(G.cycle_degree c).1,((d B).mp c).1.1⟩
  apply BinaryFamily.inclusion H.cuts_closed G.evenOn_closed
  · intro v
    simp [degreeOn]
  intro A m k
  obtain ⟨B,l,b⟩ := H.cut_has_bond ⟨m,k⟩
  exact ⟨B,l,b.1.2,b.1.1,(G.cycle_degree ((d B).mpr b)).1⟩

theorem DualOn.trees [Finite V] [Finite W] [Fintype E] [DecidableEq E]
    (d : G.DualOn H) (g : G.Connected) (h : H.Connected) (T : Finset E) :
    G.SpanningTree T ↔ H.SpanningTree Tᶜ := by
  rw [← G.trees_mem,← H.trees_mem,G.trees_eq_forests g,H.trees_eq_forests h,
    G.forests_mem,H.forests_mem,d.spanning]

theorem DualOn.count [Finite V] [Finite W] [Fintype E]
    (d : G.DualOn H) (g : G.Connected) (h : H.Connected) : G.treeCount = H.treeCount := by
  classical
  apply card_bij (fun T _ => Tᶜ)
  · intro T b
    exact H.trees_mem.mpr ((d.trees g h _).mp (G.trees_mem.mp b))
  · exact fun _ _ _ _ u => compl_injective u
  intro S b
  have p : H.SpanningTree Sᶜᶜ := by rw [compl_compl];exact H.trees_mem.mp b
  exact ⟨Sᶜ,G.trees_mem.mpr ((d.trees g h _).mpr p),compl_compl _⟩

namespace Representation
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

theorem dual_tree [DecidableEq E] (g : G.Connected) (T : Finset E) :
    G.SpanningTree T ↔ R.dual.SpanningTree Tᶜ := by
  letI := R.faces_finite
  exact R.cycle_bond.trees g R.dual_connected T

theorem dual_tree_count (g : G.Connected) : G.treeCount = R.dual.treeCount := by
  letI := R.faces_finite
  exact R.cycle_bond.count g R.dual_connected

theorem dual_even_cut [DecidableEq V] (C : Finset E) :
    G.EvenOn C ↔ R.dual.CutEdges C := R.cycle_bond.even_cut C

theorem dual_cut_even [DecidableEq R.Face] (B : Finset E) :
    G.CutEdges B ↔ R.dual.EvenOn B := by
  letI := R.faces_finite
  exact (R.cycle_bond.symm.even_cut B).symm

end Representation
end UGraph
end Xu
