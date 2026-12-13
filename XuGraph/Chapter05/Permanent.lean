import XuGraph.Chapter05.Assignment
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace Xu
open Set
noncomputable section
open scoped Classical

def rectPermanent {X Y R : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    [CommSemiring R] (Q : Matrix X Y R) : R := ∑ f : X ↪ Y, ∏ x, Q x (f x)

theorem square_permanent {X R : Type*} [Fintype X] [DecidableEq X] [CommSemiring R]
    (Q : Matrix X X R) : rectPermanent Q = Q.permanent := by
  let e : Equiv.Perm X ≃ (X ↪ X) := {
    toFun := fun p => p.symm.toEmbedding
    invFun := fun f => f.equivOfFiniteSelfEmbedding.symm
    left_inv := fun p => by ext x; apply p.symm.injective; exact (p.symm.toEmbedding.equivOfFiniteSelfEmbedding.apply_symm_apply x).trans (p.symm_apply_apply x).symm
    right_inv := fun f => by ext; rfl
  }
  unfold rectPermanent Matrix.permanent
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  change ∏ x, Q x (p.symm x) = _
  rw [← Equiv.prod_comp p (fun x => Q x (p.symm x))]
  simp

namespace UGraph.Sides
variable {V E : Type*} {G : UGraph V E} (B : G.Sides)
variable [Fintype V] [Fintype E] [DecidableEq V]

def Q : Matrix B.X B.Y ℕ :=
  G.adjMatrix.submatrix (fun x : B.X => x.val) (fun y : B.Y => y.val)

omit [Fintype V] in
theorem entry (x : B.X) (y : B.Y) :
    Nat.card {e : E // G.ends e = s(x.val,y.val)} = B.Q x y := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp [Q,adjMatrix,B.diff x.property y.property]

theorem assignment_permanent : B.assignments.ncard = rectPermanent B.Q := by
  rw [B.count_assignments,Routes,Nat.card_sigma]
  simp_rw [Nat.card_pi,B.entry]
  rfl

theorem bipartite_count (h : G.Simple) (a : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y)
    (eq : B.X.ncard = B.Y.ncard) :
    {M | G.PerfectMatching M}.ncard = B.X.ncard.factorial := by
  have u (x : B.X) (y : B.Y) : B.Q x y = 1 := by
    rw [← B.entry,Nat.card_eq_one_iff_unique]
    obtain ⟨e,m⟩ := a _ x.property _ y.property
    exact ⟨⟨fun i j => Subtype.ext (h.2 (i.property.trans j.property.symm))⟩,⟨⟨e,m⟩⟩⟩
  have b : {M | G.PerfectMatching M} = B.assignments := by
    exact Subset.antisymm (fun _ h => ⟨h.1,((B.perfect h.1).mp h).1⟩)
      (fun _ h => (B.perfect h.1).mpr ⟨h.2,eq⟩)
  rw [b,B.assignment_permanent]
  have d (s : Set V) : Fintype.card s = s.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  simp [rectPermanent,u,Fintype.card_embedding_eq,d,eq,Nat.descFactorial_self]

end UGraph.Sides
end
end Xu
