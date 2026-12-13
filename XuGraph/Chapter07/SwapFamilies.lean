import XuGraph.Chapter07.SwapNetworks
import XuGraph.Chapter07.SwapBubbles

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable {k : ℕ}

def star (n : ℕ) := fromGraph (splitGraph n 1)
def bubble (n : ℕ) := fromGraph (SimpleGraph.pathGraph n)
def generalized (n k : ℕ) := fromGraph (splitGraph n k)
def modified (n : ℕ) := fromGraph (SimpleGraph.cycleGraph n)
def complete (n : ℕ) := fromGraph (⊤ : SimpleGraph (Fin n))

theorem star_pair (i j : Fin n) : swap i j ∈ generators (splitGraph n 1) ↔
    (i.val = 0 ∧ 0 < j.val) ∨ (j.val = 0 ∧ 0 < i.val) := by
  rw [original]
  change (_ < _ ∧ _ ≤ _) ∨ (_ < _ ∧ _ ≤ _) ↔ _
  omega

theorem generalized_pair (i j : Fin n) :
    swap i j ∈ generators (splitGraph n k) ↔ (i.val < k ∧ k ≤ j.val) ∨ (j.val < k ∧ k ≤ i.val) :=
  original _ i j

theorem complete_pair (i j : Fin n) : swap i j ∈ generators (⊤ : SimpleGraph (Fin n)) ↔ i ≠ j :=
  original _ i j

theorem nontrivial_fin (t : 2 ≤ n) : Nontrivial (Fin n) :=
  Fintype.one_lt_card_iff_nontrivial.mp (by simpa)

theorem generalized_spec (h : 0 < k) (l : k < n) :
    Specification (splitGraph n k) (k*(n-k)) := by
  letI := nontrivial_fin (n := n) (by omega)
  exact properties _ (split_connected h l) (split_size l)

theorem first (n : ℕ) : generalized n 1 = star n := rfl

theorem star_spec (h : 2 ≤ n) : Specification (splitGraph n 1) (n-1) := by
  simpa using generalized_spec (k := 1) (by decide) (show 1 < n from h)

theorem bubble_spec (h : 2 ≤ n) : Specification (SimpleGraph.pathGraph n) (n-1) := by
  cases n with
  | zero => omega
  | succ m =>
    letI := nontrivial_fin h
    exact properties _ (SimpleGraph.pathGraph_connected m) (bubble_count m)

theorem modified_spec (h : 3 ≤ n) : Specification (SimpleGraph.cycleGraph n) n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  letI := nontrivial_fin (n := m+3) (by omega)
  exact properties _ SimpleGraph.cycleGraph_connected (circle_count m)

theorem complete_spec (h : 2 ≤ n) : Specification (⊤ : SimpleGraph (Fin n)) (n.choose 2) := by
  letI := nontrivial_fin h
  apply properties _ SimpleGraph.connected_top
  rw [generated_size,SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]

theorem coincide : circleSet 3 = generators (⊤ : SimpleGraph (Fin 3)) := by
  have h : SimpleGraph.cycleGraph 3 = ⊤ := by
    ext x y
    rw [SimpleGraph.cycleGraph_adj']
    change _ ↔ x ≠ y
    revert x y
    decide +kernel
  rw [circleSet,h]

end Swaps

end Cayley

end
end Xu
