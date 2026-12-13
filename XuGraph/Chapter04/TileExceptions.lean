import XuGraph.Chapter04.TileDiagram
import XuGraph.Chapter04.CurrentSystem
import XuGraph.Chapter03.PolyTetrahedron

namespace Xu
open Tiling Tiling.Diagram Grid Matrix
namespace TwoSquares

def pieces : Fin 2 → Piece := ![⟨0,0,1⟩,⟨0,1,1⟩]

theorem certificate : Certificate pieces 1 2 := by
  unfold Certificate CheckAt
  decide +kernel

def rectangle := fromGrid pieces 1 2 (by decide) certificate

def D : DGraph (Fin 3) (Fin 2) := ⟨inferInstance,![(0,1),(1,2)]⟩

theorem table : Record pieces 1 2 D 0 2 Fin.val := by
  unfold Record Touch
  decide +kernel

noncomputable def lines : rectangle.Wiring (Fin 3) :=
  wiring (by decide) certificate table

theorem exact_lines : lines.Exact := faithful (by decide) certificate table

theorem counterexample : rectangle.Simple ∧ rectangle.horizontal.augmented.order = 3 ∧
    ¬rectangle.horizontal.augmented.ThreeConnected := by
  have h : rectangle.horizontal.augmented.order = 3 :=
    (Fintype.card_congr (lines.lineEquiv exact_lines)).trans (Fintype.card_fin _)
  exact ⟨rectangle.two_simple (by decide),h,fun a => by have := a.1;omega⟩

def parallelPieces : Fin 2 → Piece := ![⟨0,0,1⟩,⟨1,0,1⟩]

theorem parallel_cert : Certificate parallelPieces 2 1 := by
  unfold Certificate CheckAt
  decide +kernel

def pair := fromGrid parallelPieces 2 1 (by decide) parallel_cert

theorem parallel : pair.Simple ∧ pair.horizontal.graph.Multigraph := by
  refine ⟨pair.two_simple (by decide),0,1,by decide,Prod.ext ?_ ?_⟩
  · apply pair.horizontal.agree
    change pair.Meets (some 0,false) (some 1,false)
    norm_num [pair,fromGrid,Squared.Meets,Squared.ordinate,Squared.startX,Squared.endX,
      Piece.tile,Tile.right,parallelPieces]
  apply pair.horizontal.agree
  change pair.Meets (some 0,true) (some 1,true)
  norm_num [pair,fromGrid,Squared.Meets,Squared.ordinate,Squared.startX,Squared.endX,
    Piece.tile,Tile.right,Tile.bottom,parallelPieces]

end TwoSquares

namespace NullCurrent

abbrev H := Grid.graph polyTetrahedronE

def D : DGraph (Fin 4) (Fin 5) := ⟨inferInstance,![(0,2),(0,3),(2,1),(3,1),(2,3)]⟩

theorem remove : H.ThreeConnected ∧ H.Simple ∧ H.Planar ∧ H.ends 0 = s(0,1) ∧
    ∀ e : Fin 5, D.underlying.ends e = H.ends e.succ :=
  ⟨polyTetrahedronThree,polyTetrahedronPlanar.1,polyTetrahedronPlanar.2.planar,rfl,by decide⟩

theorem connected : D.Connected :=
  D.connected_underlying.mpr
    (Rim.connected_check _ 0 [(0,2),(2,1),(3,3),(1,0)] (by decide) (by decide))

noncomputable def network : CapacityNetwork (Fin 4) (Fin 5) where
  graph := D
  connected := connected
  source := 0
  sink := 1
  distinct := by decide
  weight _ := 2
  nonneg _ := by norm_num

def amounts : Fin 5 → ℤ := ![1,1,1,1,0]
def potential : Fin 4 → ℤ := ![2,0,1,1]
noncomputable def g (a : Fin 5) := (amounts a : ℝ)

theorem current : D.Current 0 1 2 g := by
  have a : ∀ i, potential (D.tail i) - potential (D.head i) = amounts i := by decide
  have m : ∀ v, (D.incidence *ᵥ amounts) v = if v = 0 then 2 else if v = 1 then -2 else 0 := by
    decide +kernel
  have b (v) : D.divergence g v =
      if v = 0 then 2 else if v = 1 then -2 else 0 := by
    rw [D.divergence_incidence]
    have t := congrArg (Int.cast (R := ℝ)) (m v)
    simpa only [DGraph.realIncidence,g,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,map_apply,
      Int.coe_castRingHom,apply_ite (Int.cast (R := ℝ)),Int.cast_ofNat,Int.cast_zero,Int.cast_neg] using t
  refine ⟨⟨fun v => (potential v : ℝ),funext fun i => ?_⟩,by simp [b],fun v u t => by simp [b,u,t]⟩
  change (potential (D.tail i) : ℝ) - (potential (D.head i) : ℝ) = (amounts i : ℝ)
  exact_mod_cast a i

theorem flow : network.Flow g ∧ network.value g = 2 := by
  have m : ∀ i, 0 ≤ amounts i ∧ amounts i ≤ 2 := by decide
  refine ⟨⟨fun i => ?_,current.2.2⟩,current.2.1⟩
  change 0 ≤ (amounts i : ℝ) ∧ (amounts i : ℝ) ≤ 2
  exact_mod_cast m i

theorem zero_edge {σ : ℝ} {f : Fin 5 → ℝ} (h : D.Current 0 1 σ f) : f 4 = 0 := by
  have e := D.scale_current current (σ/2)
  rw [div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at e
  rw [D.current_unique connected h e,Pi.smul_apply,smul_eq_mul,g,show amounts 4 = 0 by decide,
    Int.cast_zero,mul_zero]

theorem impossible {E : Type*} [Fintype E] (R : Squared E) (i : Fin 5 ≃ E) :
    ¬∀ a, R.current (i a) = g a := by
  intro e
  exact (R.side_pos (i 4)).ne' ((e 4).trans (zero_edge current))

def pieces : Fin 4 → Piece := ![⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩]

theorem certificate : Certificate pieces 2 2 := by
  unfold Certificate CheckAt
  decide +kernel

def square := fromGrid pieces 2 2 (by decide) certificate

theorem after_removal : square.width = 2 ∧ square.height = 2 ∧
    (∀ i, square.current i = g i.castSucc ∧ (square.tile i).top =
      2 - (potential (D.tail i.castSucc) : ℝ)) ∧ g 4 = 0 := by
  have a : ∀ i, ((pieces i).s : ℤ) = amounts i.castSucc ∧
      ((pieces i).y : ℤ) = 2 - potential (D.tail i.castSucc) := by decide
  refine ⟨by norm_num [square,fromGrid],by norm_num [square,fromGrid],fun i => ?_,zero_edge current⟩
  change ((pieces i).s : ℝ) = (amounts i.castSucc : ℝ) ∧
    ((pieces i).y : ℝ) = 2 - (potential (D.tail i.castSucc) : ℝ)
  exact_mod_cast a i

end NullCurrent
end Xu
