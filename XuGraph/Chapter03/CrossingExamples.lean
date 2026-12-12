import XuGraph.Chapter03.GridCrossings

namespace Xu.Grid
open UGraph Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def k5E (i : Fin 10) : Fin 5 × Fin 5 :=
  ([(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)] : List (Fin 5 × Fin 5)).get i

def k5P (i : Fin 5) : Point :=
  ([(-2,82), (65,79), (23,75), (56,15), (20,66)] : List (Point)).get i

def k5C (i : Fin 1) : Fin 10 × Fin 10 :=
  ([(6,7)] : List (Fin 10 × Fin 10)).get i

theorem k5OK : hitTest k5E k5P k5C := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem k5_complete : (graph k5E).Complete := by
  refine ⟨hit_simple k5OK,?_⟩
  unfold Adj
  decide +kernel

theorem k5_number : (graph k5E).crossingNumber = 1 := by
  have b := crossing_bound (hit_simple k5OK) (by decide)
  change 10 + 6 ≤ 3*5 + (graph k5E).crossingNumber at b
  exact le_antisymm (upper k5OK) (by omega)

def k6E (i : Fin 15) : Fin 6 × Fin 6 :=
  ([(0,1), (0,2), (0,3), (0,4), (0,5), (1,2), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)] : List (Fin 6 × Fin 6)).get i

def k6P (i : Fin 6) : Point :=
  ([(45,11), (43,40), (53,65), (71,77), (5,76), (25,65)] : List (Point)).get i

def k6C (i : Fin 3) : Fin 15 × Fin 15 :=
  ([(1,6), (4,7), (10,13)] : List (Fin 15 × Fin 15)).get i

theorem k6OK : hitTest k6E k6P k6C := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem k6_complete : (graph k6E).Complete := by
  refine ⟨hit_simple k6OK,?_⟩
  unfold Adj
  decide +kernel

theorem k6_number : (graph k6E).crossingNumber = 3 := by
  have b := crossing_bound (hit_simple k6OK) (by decide)
  change 15 + 6 ≤ 3*6 + (graph k6E).crossingNumber at b
  exact le_antisymm (upper k6OK) (by omega)

def k33E (i : Fin 9) : Fin 6 × Fin 6 :=
  ([(0,3), (0,4), (0,5), (1,3), (1,4), (1,5), (2,3), (2,4), (2,5)] : List (Fin 6 × Fin 6)).get i

def k33P (i : Fin 6) : Point :=
  ([(57,19), (96,15), (30,60), (50,46), (96,66), (46,0)] : List (Point)).get i

def k33C (i : Fin 1) : Fin 9 × Fin 9 :=
  ([(1,3)] : List (Fin 9 × Fin 9)).get i

theorem k33OK : hitTest k33E k33P k33C := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def k33_part : Fin 6 → ℕ := ![0,0,0,1,1,1]

theorem k33_adj : ∀ x y, (graph k33E).Adj x y ↔ k33_part x ≠ k33_part y := by
  unfold Adj
  decide +kernel

theorem k33_number : (graph k33E).crossingNumber = 1 := by
  have b := crossing_parts (hit_simple k33OK) (by decide)
    univ (fun x => decide (x.val < 3))
    (by unfold Function.Surjective;decide +kernel) (by decide +kernel)
  have n : 9 + 4 ≤ 2*6 + (graph k33E).crossingNumber := by
    rw [show (univ : Finset (Fin 9)).card = 9 by decide +kernel] at b
    exact b
  exact le_antisymm (upper k33OK) (by omega)

def k44E (i : Fin 16) : Fin 8 × Fin 8 :=
  ([(0,4), (0,5), (0,6), (0,7), (1,4), (1,5), (1,6), (1,7), (2,4), (2,5), (2,6), (2,7), (3,4), (3,5), (3,6), (3,7)] : List (Fin 8 × Fin 8)).get i

def k44P (i : Fin 8) : Point :=
  ([(34,46), (13,60), (60,28), (75,16), (34,3), (72,65), (44,23), (58,49)] : List (Point)).get i

def k44C (i : Fin 4) : Fin 16 × Fin 16 :=
  ([(0,6), (1,7), (8,14), (9,15)] : List (Fin 16 × Fin 16)).get i

theorem k44OK : hitTest k44E k44P k44C := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def k44_part : Fin 8 → ℕ := ![0,0,0,0,1,1,1,1]

theorem k44_adj : ∀ x y, (graph k44E).Adj x y ↔ k44_part x ≠ k44_part y := by
  unfold Adj
  decide +kernel

theorem k44_number : (graph k44E).crossingNumber = 4 := by
  have b := crossing_parts (hit_simple k44OK) (by decide)
    univ (fun x => decide (x.val < 4))
    (by unfold Function.Surjective;decide +kernel) (by decide +kernel)
  have n : 16 + 4 ≤ 2*8 + (graph k44E).crossingNumber := by
    rw [show (univ : Finset (Fin 16)).card = 16 by decide +kernel] at b
    exact b
  exact le_antisymm (upper k44OK) (by omega)

def k223E (i : Fin 16) : Fin 7 × Fin 7 :=
  ([(0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6)] : List (Fin 7 × Fin 7)).get i

def k223P (i : Fin 7) : Point :=
  ([(58,33), (17,67), (43,37), (78,59), (53,10), (64,51), (37,54)] : List (Point)).get i

def k223C (i : Fin 2) : Fin 16 × Fin 16 :=
  ([(4,11), (8,15)] : List (Fin 16 × Fin 16)).get i

theorem k223OK : hitTest k223E k223P k223C := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def k223_part : Fin 7 → ℕ := ![0,0,1,1,2,2,2]

theorem k223_adj : ∀ x y, (graph k223E).Adj x y ↔ k223_part x ≠ k223_part y := by
  unfold Adj
  decide +kernel

theorem k223_number : (graph k223E).crossingNumber = 2 := by
  have b := crossing_parts (hit_simple k223OK) (by decide)
    ({2,3,4,7,8,9,10,11,12,13,14,15} : Finset (Fin 16)) (fun x => decide (x.val < 4))
    (by unfold Function.Surjective;decide +kernel) (by decide +kernel)
  have n : 12 + 4 ≤ 2*7 + (graph k223E).crossingNumber := by
    rw [show (({2,3,4,7,8,9,10,11,12,13,14,15} : Finset (Fin 16)) : Finset (Fin 16)).card = 12 by decide +kernel] at b
    exact b
  exact le_antisymm (upper k223OK) (by omega)

end Xu.Grid
