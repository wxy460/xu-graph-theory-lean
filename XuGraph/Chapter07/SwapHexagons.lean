import XuGraph.Chapter07.SwapCompare

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

namespace Diagram

def two (i : Fin 2) : Perm (Fin 2) := if i = 0 then 1 else swap 0 1
def six (i : Fin 6) := Six.element i
def values {n : ℕ} (g : Perm (Fin n)) := List.ofFn fun i => (g i).val + 1

def smallStep (j : Fin 3) : Perm (Fin 3) :=
  ([swap 0 1,swap 0 2,swap 1 2] : List (Perm (Fin 3))).get j

def row2 (i : Fin 2) := [values (two i),values (two i * swap 0 1)]
def row3 (i : Fin 6) := values (six i) :: List.ofFn (fun j => values (six i * smallStep j))

theorem values_inj (n : ℕ) : Function.Injective (values (n := n)) := by
  intro p q h
  ext x
  exact Nat.add_right_cancel (congrFun (List.ofFn_injective h) x)

theorem two_points : Function.Bijective two := by
  have h : ∀ i j, (∀ k, two i k = two j k) → i = j := by decide +kernel
  exact (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun i j t => h i j (DFunLike.congr_fun t),by rw [Fintype.card_perm,Fintype.card_fin];rfl⟩

theorem two_moves (i : Fin 2) : two i * swap 0 1 = two (i+1) := by
  apply Perm.ext;intro j;revert i j;decide +kernel

theorem three_points : Function.Bijective six := Six.numbering.bijective

theorem three_moves (i : Fin 6) (j : Fin 3) (q : Six.Sym) :
    (row3 i)[j.val+1]? = some (values q) ↔ six i * smallStep j = q := by
  fin_cases j <;> simp [row3,(values_inj 3).eq_iff]

theorem two_equal : splitGraph 2 1 = SimpleGraph.pathGraph 2 := by
  ext x y
  rw [SimpleGraph.pathGraph_adj]
  change (_ < _ ∧ _ ≤ _) ∨ (_ < _ ∧ _ ≤ _) ↔ _
  omega

theorem exactly_two (p q : Perm (Fin 2)) : (star 2).Adj p q ↔ q = p * swap 0 1 := by
  rw [star,two_equal,fromGraph,adjacent]
  change _ ∈ bubbleSet (1+1) ↔ _
  rw [bubble_steps]
  constructor
  · rintro ⟨i,e⟩
    fin_cases i
    exact (inv_mul_eq_iff_eq_mul).mp e
  exact fun e => ⟨0,(inv_mul_eq_iff_eq_mul).mpr e⟩

def starOrder (i : Fin 6) : Fin 6 := ([0,1,3,4,2,5] : List (Fin 6)).get i
def bubbleOrder (i : Fin 6) : Fin 6 := ([0,1,2,5,3,4] : List (Fin 6)).get i

theorem star_walk (i : Fin 6) :
    six (starOrder i) * (if i.val % 2 = 0 then swap 0 1 else swap 0 2) =
      six (starOrder (i+1)) := by
  apply Perm.ext;intro k;revert i k;decide +kernel

theorem bubble_walk (i : Fin 6) :
    six (bubbleOrder i) * (if i.val % 2 = 0 then swap 0 1 else swap 1 2) =
      six (bubbleOrder (i+1)) := by
  apply Perm.ext;intro k;revert i k;decide +kernel

theorem orders : (List.ofFn starOrder).Nodup ∧ (List.ofFn bubbleOrder).Nodup := by decide +kernel

end Diagram

end Swaps

end Cayley

end
end Xu
