import XuGraph.Chapter03.FundamentalCover

namespace Xu.UGraph.FourBases
open Finset Grid
set_option maxHeartbeats 800000

def path : Finset (Fin 6) := {0,3,5}
def star : Finset (Fin 6) := {0,1,2}

def pathCycles : Fin 6 → Finset (Fin 6) :=
  ![∅,{0,1,3},{0,2,3,5},∅,{3,4,5},∅]
def starCycles : Fin 6 → Finset (Fin 6) :=
  ![∅,∅,∅,{0,1,3},{0,2,4},{1,2,5}]

def left : Fin 6 → Finset (Fin 4) := ![{0},∅,∅,{0,1},∅,{0,1,2}]
def tips : Fin 6 → Finset (Fin 4) := ![{1},{2},{3},∅,∅,∅]

theorem certify {T : Finset (Fin 6)} (S : Fin 6 → Finset (Fin 4))
    (k : ∀ i ∈ T, ∀ j ∈ T, ¬ ((k4E j).1 ∈ S i ↔ (k4E j).2 ∈ S i) ↔ j = i)
    (n : T.card + 1 = 4) : Kfour.SpanningTree T := by
  apply Kfour.tree_of_forest_size _ n
  apply Kfour.forest_on_iff.mpr
  intro i h
  refine ⟨S i,fun j m => ?_⟩
  rw [Kfour.sides (show Kfour.ends j = s((k4E j).1,(k4E j).2) from rfl)]
  exact k i h j m

theorem path_tree : Kfour.SpanningTree path := certify left (by decide +kernel) (by decide)

theorem star_tree : Kfour.SpanningTree star := certify tips (by decide +kernel) (by decide)

theorem path_system : Kfour.FundamentalSystem path pathCycles :=
  fundamental_test (Kfour.tree_as_forest path_tree) (by decide +kernel) (by decide +kernel)

theorem star_system : Kfour.FundamentalSystem star starCycles :=
  fundamental_test (Kfour.tree_as_forest star_tree) (by decide +kernel) (by decide +kernel)

theorem middle_edge : systemCount path pathCycles 3 = 3 := by decide +kernel

theorem counterexample : Kfour.Planar ∧ ¬Kfour.EveryFundamentalThin :=
  ⟨(straight k4OK).planar,fun h => by have k := h _ _ path_system 3;rw [middle_edge] at k;omega⟩

theorem star_cover : Kfour.FundamentalDoubleCover := by
  refine ⟨star,starCycles,{3,5,4},star_system,?_,by decide +kernel⟩
  exact triangle_cycle k4_complete.1 (x := 1) (y := 2) (z := 3)
    (a := 3) (b := 5) (c := 4) rfl rfl Sym2.eq_swap

end Xu.UGraph.FourBases
