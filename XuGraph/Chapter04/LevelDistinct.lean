import XuGraph.Chapter04.LevelCorners
import XuGraph.Chapter04.ThirteenResult

namespace Xu.Tiling
open Finset
noncomputable section
open scoped Classical
namespace Squared

variable {I J : Type} [Fintype I] [Fintype J] {R : Squared I} {S : Squared J}
  {k : ℝ} {lr ud : Bool} {e : I ≃ J}

def gridCount (R : Squared I) := #R.heights + #R.swap.heights

theorem Aligned.grid_le (h : R.Aligned S k lr ud e) : #R.heights ≤ #S.heights := by
  let f (x : ℝ) := if ud then S.height-k*x else k*x
  have inj : Function.Injective f := by
    intro x y
    cases ud <;> simp only [f,Bool.false_eq_true,if_false,if_true,sub_right_inj,
      mul_right_inj' h.pos.ne',imp_self]
  rw [← card_image_of_injective R.heights inj]
  apply card_le_card
  intro x u
  obtain ⟨b,r,rfl⟩ := mem_image.mp u
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp r
  refine mem_image.mpr ⟨(i.map e,if ud then !j else j),mem_univ _,?_⟩
  cases i with
  | none =>
    cases j <;> cases ud <;> simp [ordinate,f,h.tall]
  | some i =>
    cases j <;> cases ud <;>
      simp [ordinate,f,h.top,h.bottom,Axis.start,Axis.finish]

theorem Aligned.grid_eq (h : R.Aligned S k lr ud e) : R.gridCount = S.gridCount :=
  congrArg₂ Nat.add (h.grid_le.antisymm h.symm.grid_le) (h.swap.grid_le.antisymm h.swap.symm.grid_le)

theorem Similar.grid_eq (h : R.Similar S) : R.gridCount = S.gridCount := by
  obtain ⟨k,lr,ud,e,a|a⟩ := aligned_iff.mp h
  · exact a.grid_eq
  have eq : R.gridCount = R.swap.gridCount := Nat.add_comm _ _
  exact eq.trans a.grid_eq

end Squared

namespace Frame
variable {n : ℕ}

def atCorner (p : Template n) (sw : Bool) : Port (Fin n) → ℕ
  | (none,false) => 0
  | (none,true) => if sw then p.width else p.height
  | (some i,false) => if sw then (p.piece i).x else (p.piece i).y
  | (some i,true) => if sw then (p.piece i).r else (p.piece i).b

def distinctCoords (p : Template n) (sw : Bool) := #(univ.image (atCorner p sw))

theorem figure_heights (p : Template n) (h : Valid p) (c : 2 ≤ n) (sw : Bool) :
    #(if sw then (figure p h c).swap else figure p h c).heights = distinctCoords p sw := by
  let f : ℕ → ℝ := (↑)
  have a : Function.Injective f := Nat.cast_injective
  have g : (if sw then (figure p h c).swap else figure p h c).ordinate = f ∘ atCorner p sw := by
    funext x
    obtain ⟨q,b⟩ := x
    cases sw <;> cases q <;> cases b <;> first | rfl | exact (Nat.cast_zero (R := ℝ)).symm | exact Piece.right _ | exact Piece.bottom _
  rw [distinctCoords,← card_image_of_injective _ a,image_image,Squared.heights,g]

end Frame
namespace Thirteen
open Frame

theorem same_sides_grids :
    #(form 4).heights = 7 ∧ #(form 4).swap.heights = 9 ∧
    #(form 5).heights = 7 ∧ #(form 5).swap.heights = 8 := by
  have a : distinctCoords (examples 4) false = 7 ∧ distinctCoords (examples 4) true = 9 ∧
      distinctCoords (examples 5) false = 7 ∧ distinctCoords (examples 5) true = 8 := by
    decide +kernel
  exact ⟨(figure_heights (examples 4) (correct 4) (by decide) false).trans a.1,
    (figure_heights (examples 4) (correct 4) (by decide) true).trans a.2.1,
    (figure_heights (examples 5) (correct 5) (by decide) false).trans a.2.2.1,
    (figure_heights (examples 5) (correct 5) (by decide) true).trans a.2.2.2⟩

theorem by_grids : ¬ (form 4).Similar (form 5) := by
  intro e
  have h := e.grid_eq
  rw [Squared.gridCount,Squared.gridCount,same_sides_grids.1,same_sides_grids.2.1,
    same_sides_grids.2.2.1,same_sides_grids.2.2.2] at h
  contradiction

end Thirteen
end
end Xu.Tiling
