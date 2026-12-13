import XuGraph.Chapter03.DMPTrace
import XuGraph.Chapter03.PetersenSubdivision

namespace Xu.DMP
open UGraph
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

def edgeList {m n : ℕ} (g : Fin m → Fin n × Fin n) : List Edge :=
  (List.finRange m).map fun i => ((g i).1.val,(g i).2.val)

def boardE : Fin 18 → Fin 8 × Fin 8 :=
  ![(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 5), (2, 6), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7)]

def boardP : Fin 8 → Grid.Point :=
  ![(-4, -458), (-81, -105), (59, -27), (198, 51), (456, 277), (-460, 212), (-116, 53), (82, 130)]

def board : Input := ⟨edgeList boardE,[1, 2, 3, 4, 5, 6],
  [([1, 5], 0), ([2, 6], 2), ([1, 0, 2], 2), ([0, 3], 1), ([0, 4], 1), ([0, 5], 1), ([3, 7, 4], 6), ([2, 7], 0), ([5, 7], 0), ([6, 7], 1)]⟩

theorem board_run : board.complete 12 := by decide +kernel
theorem board_grid : Grid.test boardE boardP := by decide +kernel

theorem board_planar : (Grid.graph boardE).StraightPlanar :=
  Grid.straight board_grid

def obstructionE : Fin 16 → Fin 8 × Fin 8 :=
  ![(0, 1), (1, 2), (2, 3), (3, 7), (7, 6), (6, 5), (5, 4), (4, 0), (0, 2), (0, 3), (1, 5), (1, 6), (2, 5), (2, 6), (4, 7), (5, 7)]

def obstructionDrawn : Fin 12 → Fin 8 × Fin 8 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 3), (3, 7), (4, 5), (5, 6), (6, 7)]

def obstructionP : Fin 8 → Grid.Point :=
  ![(-96, -454), (-136, 124), (138, -84), (460, -216), (-372, -193), (-460, 237), (-57, 459), (438, 217)]

def obstruction : Input := ⟨edgeList obstructionE,[0, 1, 2, 3, 7, 6, 5, 4],
  [([0, 2], 0), ([1, 5], 2), ([0, 3], 3), ([1, 6], 3)]⟩

theorem obstruction_run : obstruction.blocked (2, 5) := by decide +kernel
theorem obstruction_grid : Grid.test obstructionDrawn obstructionP := by decide +kernel

def exerciseLE : Fin 12 → Fin 6 × Fin 6 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 4), (1, 3), (0, 2), (2, 4), (3, 5), (1, 5)]

def exerciseLP : Fin 6 → Grid.Point :=
  ![(459, 270), (-26, -460), (137, 68), (-59, -34), (-50, 202), (-460, 434)]

def exerciseL : Input := ⟨edgeList exerciseLE,[0, 1, 2, 3, 4, 5],
  [([0, 2], 0), ([1, 3], 2), ([1, 5], 0), ([0, 4], 4), ([2, 4], 0), ([3, 5], 4)]⟩

theorem exerciseL_run : exerciseL.complete 8 := by decide +kernel
theorem exerciseL_grid : Grid.test exerciseLE exerciseLP := by decide +kernel

theorem exerciseL_planar : (Grid.graph exerciseLE).StraightPlanar :=
  Grid.straight exerciseL_grid

def exerciseRE : Fin 15 → Fin 8 × Fin 8 :=
  ![(1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 0), (0, 6), (0, 5), (7, 2), (7, 3), (6, 1), (5, 1), (1, 4), (1, 3)]

def exerciseRP : Fin 8 → Grid.Point :=
  ![(410, 453), (-155, 105), (73, -151), (-230, -459), (-459, -67), (-305, 454), (170, 209), (460, -333)]

def exerciseR : Input := ⟨edgeList exerciseRE,[0, 7, 6, 5],
  [([0, 6], 0), ([5, 1, 6], 2), ([1, 4, 5], 1), ([1, 3, 4], 0), ([1, 2, 3], 0), ([2, 7], 0), ([3, 7], 1)]⟩

theorem exerciseR_run : exerciseR.complete 9 := by decide +kernel
theorem exerciseR_grid : Grid.test exerciseRE exerciseRP := by decide +kernel

theorem exerciseR_planar : (Grid.graph exerciseRE).StraightPlanar :=
  Grid.straight exerciseR_grid

def fiveDrawn : Fin 9 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (3, 4)]

def fiveP : Fin 5 → Grid.Point :=
  ![(-114, 97), (55, -460), (-460, 295), (460, 231), (106, -30)]

def five : Input := ⟨edgeList Grid.k5E,[0, 1, 2, 3, 4],
  [([0, 2], 0), ([1, 3], 2), ([1, 4], 0), ([0, 3], 4)]⟩

theorem five_run : five.blocked (2, 4) := by decide +kernel
theorem five_grid : Grid.test fiveDrawn fiveP := by decide +kernel

def threeThreeDrawn : Fin 8 → Fin 6 × Fin 6 :=
  ![(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5)]

def threeThreeP : Fin 6 → Grid.Point :=
  ![(-56, -454), (-65, 455), (-164, -2), (459, 43), (-460, -30), (132, 31)]

def threeThree : Input := ⟨edgeList Grid.k33E,[0, 3, 1, 4, 2, 5],
  [([0, 4], 0), ([1, 5], 2)]⟩

theorem threeThree_run : threeThree.blocked (2, 3) := by decide +kernel
theorem threeThree_grid : Grid.test threeThreeDrawn threeThreeP := by decide +kernel

def petE : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (6, 8), (7, 9), (8, 5), (9, 6), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)]

def petDrawn : Fin 8 → Fin 10 × Fin 10 :=
  ![(0, 1), (0, 4), (0, 5), (1, 2), (2, 3), (2, 7), (3, 4), (5, 7)]

def petP : Fin 10 → Grid.Point :=
  ![(-14, -460), (-70, 4), (50, 457), (-459, 282), (-454, -283), (450, -380), (248, -254), (446, 199), (-182, -212), (-316, -212)]

def pet : Input := ⟨edgeList petE,[0, 1, 2, 3, 4],
  [([0, 5, 7, 2], 0)]⟩

theorem pet_run : pet.blocked (1, 6) := by decide +kernel
theorem pet_grid : Grid.test petDrawn petP := by decide +kernel

abbrev single : Set (Fin 3 × Fin 3) := {(0,0)}
def pin : Fin 3 ⊕ Fin 3 → Fin 8
  | .inl i => ![1,2,7] i
  | .inr i => ![3,5,6] i
def label := Sum.elim pin (fun _ : ↥single => (0 : Fin 8))

theorem obstruction_subdivision :
    (Grid.graph obstructionE).ContainsSubdivision (biclique (Fin 3)) := by
  apply ContainsSubdivision.one_round (biclique_simple _) single (Set.toFinite _)
    ⟨label,by unfold Function.Injective;decide +kernel⟩
  · have a : ∀ e : Fin 3 × Fin 3, e ∉ single →
        (Grid.graph obstructionE).Adj (pin (.inl e.1)) (pin (.inr e.2)) := by
      unfold Adj
      decide +kernel
    intro e m x y h
    change s(Sum.inl e.1,Sum.inr e.2) = s(x,y) at h
    rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a _ m
    exact (Grid.graph obstructionE).adj_symm (a _ m)
  intro e x h
  change x ∈ s(Sum.inl e.val.1,Sum.inr e.val.2) at h
  obtain ⟨v,rfl⟩ := e
  rcases Sym2.mem_iff.mp h with rfl|rfl
  · exact ⟨0,Sym2.eq_swap⟩
  exact ⟨9,Sym2.eq_swap⟩

theorem obstruction_nonplanar : (Grid.graph obstructionE).Nonplanar :=
  obstruction_subdivision.nonplanar nonplanar_biclique_three

theorem five_nonplanar : (Grid.graph Grid.k5E).Nonplanar :=
  nonplanar_complete_five Grid.k5_complete (by decide)

theorem threeThree_nonplanar : (Grid.graph Grid.k33E).Nonplanar :=
  fun h => Nat.one_ne_zero (Grid.k33_number.symm.trans ((crossing_zero _).mpr h))

def petIndex (u : Bool × Fin 5) : Fin 10 :=
  ⟨if u.1 then u.2.val + 5 else u.2.val,by split <;> omega⟩

theorem pet_nonplanar : (Grid.graph petE).Nonplanar := by
  intro h
  apply petersen_nonplanar
  refine h.of_adj petersen_girth.1 ⟨petIndex,by unfold Function.Injective;decide +kernel⟩ ?_
  intro x y
  change petersen.Adj x y → (Grid.graph petE).Adj (petIndex x) (petIndex y)
  revert x y
  unfold Adj
  decide +kernel

end Xu.DMP
