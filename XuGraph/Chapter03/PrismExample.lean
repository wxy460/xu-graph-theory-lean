import XuGraph.Chapter03.TutteGraph
import XuGraph.Chapter03.HamiltonCuts
import XuGraph.Chapter03.GridPrism

namespace Xu.Grid
open Finset UGraph
set_option maxHeartbeats 7200000
set_option maxRecDepth 8000

def prismPiece (i : Fin 2) : Fin 15 ↪ Fin 38 where
  toFun x := ⟨15*i.val + x.val,by omega⟩
  inj' := by intro x y h; apply Fin.ext;exact Nat.add_left_cancel (congrArg Fin.val h)

def prismSpoke (i : Fin 2) : Fin 57 := ⟨48+i.val,by omega⟩

theorem prism_pieces :
    (∀ (i : Fin 2) (e : Fin 21), (graph prismE).ends ⟨21*i.val + e.val,by omega⟩ =
      ((graph fragmentE).ends e).map (prismPiece i)) ∧
    (∀ i, (graph prismE).ends (prismSpoke i) = s(prismPiece i 0,⟨37-3*i.val,by omega⟩)) ∧
    (∀ i : Fin 2, (graph prismE).ends ⟨42+i.val,by omega⟩ = s(prismPiece i 4,30)) ∧
    (∀ i : Fin 2, (graph prismE).ends ⟨44+i.val,by omega⟩ = s(prismPiece i 6,⟨31+i.val,by omega⟩)) := by
  decide +kernel

theorem prism_edges : ∀ (i : Fin 2) (e : Fin 57), e ≠ prismSpoke i →
    (∃ a, (graph prismE).ends e = ((graph fragmentE).ends a).map (prismPiece i)) ∨
    ((∀ v, prismPiece i v ∈ (graph prismE).ends e → v = 6 ∨ v = 4) ∧
      (∀ a b, (graph prismE).ends e ≠ s(prismPiece i a,prismPiece i b))) := by
  decide +kernel

theorem prism_spokes {C : Finset (Fin 57)} (h : (graph prismE).HamiltonEdges C)
    (i : Fin 2) : prismSpoke i ∈ C := by
  apply fragment_forces h (prismPiece i) _ _ (prism_edges i)
  refine ⟨30,?_⟩
  rintro ⟨u,e⟩
  have n := congrArg Fin.val e
  change 15 * i.val + u.val = 30 at n
  omega

theorem prism_nonhamiltonian : (graph prismE).NonHamiltonian := by
  intro ham
  obtain ⟨C,h⟩ := hamilton_edges_iff.mp ham
  have left : useEdge C 48 = 1 := if_pos (prism_spokes h 0)
  have right : useEdge C 49 = 1 := if_pos (prism_spokes h 1)
  have a0 := cut_three h {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14} 42 44 48 (by decide +kernel) (by decide)
  have a1 := cut_three h {15,16,17,18,19,20,21,22,23,24,25,26,27,28,29} 43 45 49 (by decide +kernel) (by decide)
  have a2 := cut_three h {30} 42 43 47 (by decide +kernel) (by decide)
  have a3 := cut_three h {31} 44 46 50 (by decide +kernel) (by decide)
  have a4 := cut_three h {32} 45 46 51 (by decide +kernel) (by decide)
  have a5 := cut_three h {33} 47 52 56 (by decide +kernel) (by decide)
  have a6 := cut_three h {34} 49 52 53 (by decide +kernel) (by decide)
  have a7 := cut_three h {35} 51 53 54 (by decide +kernel) (by decide)
  have a8 := cut_three h {36} 50 54 55 (by decide +kernel) (by decide)
  have a9 := cut_three h {37} 48 55 56 (by decide +kernel) (by decide)
  have a10 := cut_hit h {31,32,35,36} {44,45,53,55} (by decide +kernel) (by decide)
  have a11 := cut_hit h {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,30,33,37} {43,44,52,55} (by decide +kernel) (by decide)
  have a12 := cut_hit h {15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,33,34} {42,45,53,56} (by decide +kernel) (by decide)
  simp [sum_insert] at a10 a11 a12
  have b42 := use_le C 42
  have b43 := use_le C 43
  have b44 := use_le C 44
  have b45 := use_le C 45
  have b46 := use_le C 46
  have b47 := use_le C 47
  have b50 := use_le C 50
  have b51 := use_le C 51
  have b52 := use_le C 52
  have b53 := use_le C 53
  have b54 := use_le C 54
  have b55 := use_le C 55
  have b56 := use_le C 56
  omega

end Xu.Grid
