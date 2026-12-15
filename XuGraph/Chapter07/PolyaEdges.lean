import XuGraph.Chapter07.PolyaFour

namespace Xu
open Finset Equiv MulAction
open scoped Classical
noncomputable section

namespace Polya

variable {G X Y Z : Type*} [Group G] {R : Type*} [CommSemiring R]

open UGraph.DegreeRace

variable {n : ℕ}

def weights (t : R) (b : Bool) := if b then t else 1

theorem size (t : R) (f : Ink n) : mass (pairAction n) (weights t) f =
    t ^ (drawing n f).val.card := by
  change (∏ e, if f.color e then t else 1) = t ^ (univ.filter (fun e => f.color e = true)).card
  rw [← prod_filter,prod_const]

def inventory (n : ℕ) (t : R) :=
  letI : Fintype (Models n) := Fintype.ofFinite _
  ∑ c : Models n, t ^ (drawing n c.out).val.card

theorem edge_count (n : ℕ) (t : R) :
    ∑ π : Labels n, (letI : Fintype (Cycles (rename π)) := Fintype.ofFinite _
      ∏ c : Cycles (rename π), (1 + t ^ length (rename π) c)) =
      inventory n t * (n+1).factorial := by
  have s := enumeration (pairAction n) (weights t)
  rw [Fintype.card_perm,Fintype.card_fin] at s
  rw [← show orbitSum (Labels n) (mass _ (weights t) : Ink n → R) = inventory n t by
    exact sum_congr rfl fun c _ => size t c.out,← s]
  refine sum_congr rfl fun π _ => ?_
  change _ = factor (weights t) (rename π)
  apply prod_congr rfl
  intro c _
  simp [weights,add_comm]

namespace Four

theorem same_ink (i : Fin 24) (f : Ink 3) :
    f ∈ fixedBy (Ink 3) (perm i) ↔ ∀ e, f.color (pairs (root i e)) = f.color (pairs e) := by
  rw [fixed_iff]
  constructor
  · intro h e
    exact constant h ((cycle_eq _ _ _).mp (on_root i e))
  intro h e
  obtain ⟨a,rfl⟩ := pairs.surjective e
  change f.color (action i (pairs a)) = _
  rw [action,← moves,← h (move i a),invariant,h]

set_option maxHeartbeats 2200000 in
theorem tally_by_count :
    ((List.finRange 24).filter fun i => cycles i == 6).length = 1 ∧
    ((List.finRange 24).filter fun i => cycles i == 4).length = 9 ∧
    ((List.finRange 24).filter fun i => cycles i == 2).length = 14 := by decide +kernel

end Four

end Polya

end
end Xu
