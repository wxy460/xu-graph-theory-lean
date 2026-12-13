import XuGraph.Chapter04.TileDiagram
import XuGraph.Chapter04.CurrentSystem
import XuGraph.Chapter04.TileFigures
import XuGraph.Chapter02.Figure217

namespace Xu
open Tiling Tiling.Diagram Matrix MatrixExamples Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Figure431

def D : DGraph (Fin 6) (Fin 9) :=
  ⟨inferInstance,![(0,1),(0,2),(0,3),(2,1),(2,4),(4,1),(4,3),(1,5),(3,5)]⟩

def levels : Fin 6 → ℕ := ![0,25,16,28,23,61]

theorem table : Record pieces 69 61 D 0 5 levels := by
  unfold Record Touch
  decide +kernel

noncomputable def lines : rectangle.Wiring (Fin 6) :=
  wiring (by decide) certificate table

theorem exact_lines : lines.Exact := faithful (by decide) certificate table

noncomputable def identification : rectangle.horizontal.graph.Iso D := lines.iso exact_lines

def potential : Fin 6 → ℤ := ![61,36,45,33,38,0]

def flow : Fin 9 → ℕ := ![25,16,28,9,7,2,5,36,33]

theorem values : (∀ i, (pieces i).s = flow i) ∧
    (∀ v, 61 - (levels v : ℤ) = potential v) ∧
    ∀ i, potential (D.tail i) - potential (D.head i) = (flow i : ℤ) := by decide +kernel

theorem value : D.Current 0 5 69 (fun i => (flow i : ℝ)) ∧
    lines.network.Flow (fun i => (flow i : ℝ)) := by
  have e : (fun i => (flow i : ℝ)) = rectangle.current :=
    funext fun i => congrArg Nat.cast (values.1 i).symm
  have g := CapacityNetwork.current lines.flow lines.cutVector
  rw [lines.value,dimensions.2.1] at g
  rw [e]
  exact ⟨g,lines.flow⟩

end Figure431

namespace Figure432

def number : Fin 9 → Fin 9 := ![0,1,2,3,8,7,5,4,6]

def tileOrder : Fin 9 ≃ Fin 9 where
  toFun := number
  invFun := ![0,1,2,3,7,6,8,5,4]
  left_inv := by unfold Function.LeftInverse;decide
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide

def D : DGraph (Fin 6) (Fin 9) := ⟨inferInstance,six.ends ∘ number⟩

def levels : Fin 6 → ℕ := ![0,18,32,22,15,23]

theorem table : Record Figure429.pieces 33 32 D 0 2 levels := by
  unfold Record Touch
  decide +kernel

noncomputable def lines : Figure429.rectangle.Wiring (Fin 6) :=
  wiring (by decide) Figure429.certificate table

theorem exact_lines : lines.Exact := faithful (by decide) Figure429.certificate table

noncomputable def identification : Figure429.rectangle.horizontal.graph.Iso six :=
  ⟨lines.lineEquiv exact_lines,tileOrder,fun _ => rfl⟩

def K := six.incidence.submatrix ![0,1,5,3,4] id
def g : Fin 9 → ℤ := ![36,30,14,16,20,2,18,28,8]
def potential : Fin 6 → ℤ := ![64,28,0,20,34,18]

theorem rows :
    K = !![1,1,0,0,0,0,0,0,0;
     -1,0,0,0,0,0,0,1,1;
     0,0,0,-1,0,-1,1,0,0;
     0,0,-1,0,1,1,0,0,-1;
     0,-1,1,1,0,0,0,0,0] := by
  apply Matrix.ext
  decide +kernel

theorem equations : K *ᵥ g = ![66,0,0,0,0] ∧ Figure214.C *ᵥ g = 0 := by
  constructor <;> funext i <;> revert i <;> decide +kernel

theorem solution : six.Current 0 2 66 (fun i => (g i : ℝ)) := by
  have a : ∀ i, potential (six.tail i) - potential (six.head i) = g i := by decide +kernel
  have m : ∀ v, (six.incidence *ᵥ g) v = if v = 0 then 66 else if v = 2 then -66 else 0 := by
    decide +kernel
  have b (v) : six.divergence (fun i => (g i : ℝ)) v =
      if v = 0 then 66 else if v = 2 then -66 else 0 := by
    rw [six.divergence_incidence]
    have t := congrArg (Int.cast (R := ℝ)) (m v)
    simpa only [DGraph.realIncidence,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,map_apply,
      Int.coe_castRingHom,apply_ite (Int.cast (R := ℝ)),Int.cast_ofNat,Int.cast_zero,Int.cast_neg] using t
  refine ⟨⟨fun v => (potential v : ℝ),funext fun i => ?_⟩,by simp [b],fun v u t => by simp [b,u,t]⟩
  change (potential (six.tail i) : ℝ) - (potential (six.head i) : ℝ) = (g i : ℝ)
  exact_mod_cast a i

theorem unique {f : Fin 9 → ℝ} (h : six.Current 0 2 six.treeCount f) :
    f = fun i => (g i : ℝ) := by
  rw [Figure217.tree_count,Nat.cast_ofNat] at h
  exact six.current_unique Figure217.connected h solution

noncomputable def doubled := Figure429.rectangle.scale (show (0 : ℝ) < 2 by norm_num)

theorem enlarged : doubled.Perfect ∧ doubled.width = 66 ∧ doubled.height = 64 ∧
    ∀ i, doubled.current i = (g (tileOrder i) : ℝ) := by
  have m : ∀ i, 2 * ((Figure429.pieces i).s : ℤ) = g (number i) := by decide +kernel
  refine ⟨Figure429.perfect.scale _,?_,?_,fun i => ?_⟩
  · norm_num [doubled,Squared.scale,Figure429.dimensions.2.1]
  · norm_num [doubled,Squared.scale,Figure429.dimensions.2.2]
  change 2 * ((Figure429.pieces i).s : ℝ) = (g (number i) : ℝ)
  exact_mod_cast m i

def network : CapacityNetwork (Fin 6) (Fin 9) where
  graph := six
  connected := Figure217.connected
  source := 0
  sink := 2
  distinct := by decide
  weight _ := 66
  nonneg _ := by norm_num

theorem flow : network.Flow (fun i => (g i : ℝ)) ∧ network.value (fun i => (g i : ℝ)) = 66 := by
  have b : ∀ i, 0 ≤ g i ∧ g i ≤ 66 := by decide
  refine ⟨⟨fun i => ?_,solution.2.2⟩,solution.2.1⟩
  change 0 ≤ (g i : ℝ) ∧ (g i : ℝ) ≤ 66
  exact_mod_cast b i

end Figure432
end Xu
