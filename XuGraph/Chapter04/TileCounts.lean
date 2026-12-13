import XuGraph.Chapter04.TileAssembly
import XuGraph.Chapter04.TileFigures

namespace Xu.Tiling

def table42 : List (ℕ × ℕ) :=
  [(9,2),(10,6),(11,22),(12,67),(13,213),(14,744),(15,2609),(16,9016),(17,31426),(18,110384)]

def table43 : List (ℕ × ℕ) :=
  [(21,1),(22,8),(23,12),(24,26),(25,160),(26,441),(27,1152),(28,3001),
    (29,7901),(30,20566),(31,54541)]

namespace Squared
variable {I J : Type} [Fintype I] [Fintype J]

def Similar (R : Squared I) (T : Squared J) :=
  ∃ (k : ℝ) (swap lr ud : Bool) (e : I ≃ J), 0 < k ∧
    T.width = k * (if swap then R.height else R.width) ∧
    T.height = k * (if swap then R.width else R.height) ∧
    ∀ i, let u := if swap then (R.tile i).swap else R.tile i
         (T.tile (e i)).side = k * u.side ∧
         (T.tile (e i)).left = (if lr then T.width - k * u.right else k * u.left) ∧
         (T.tile (e i)).top = (if ud then T.height - k * u.bottom else k * u.top)

theorem two_nines : Figure429.rectangle.Perfect ∧ Figure429.rectangle.Simple ∧
    Figure431.rectangle.Perfect ∧ Figure431.rectangle.Simple ∧
    ¬ Figure429.rectangle.Similar Figure431.rectangle := by
  refine ⟨Figure429.perfect,Figure429.simple,Figure431.perfect,Figure431.simple,?_⟩
  rintro ⟨k,u,_,_,_,_,a,b,_⟩
  rw [Figure431.dimensions.2.1,Figure429.dimensions.2.2,Figure429.dimensions.2.1] at a
  rw [Figure431.dimensions.2.2,Figure429.dimensions.2.2,Figure429.dimensions.2.1] at b
  cases u <;> simp only [Bool.false_eq_true,if_false,if_true] at a b <;> linarith

def Count (n m : ℕ) (P : Squared (Fin n) → Prop) :=
  ∃ f : Fin m → Squared (Fin n), (∀ i, P (f i)) ∧
    (∀ i j, (f i).Similar (f j) → i = j) ∧
    ∀ R, P R → ∃ i, R.Similar (f i)

def RectangleCounts := ∀ p ∈ table42, Count p.1 p.2 (fun R => R.Perfect ∧ R.Simple)

def SquareCounts := ∀ p ∈ table43, Count p.1 p.2 (fun R => R.Perfect ∧ R.Simple ∧ R.IsSquare)

def LeastPerfectSquare :=
  ∀ (E : Type) [Fintype E] (R : Squared E), R.IsSquare → R.Perfect → 21 ≤ R.order

def UniquePerfectSquare :=
  ∀ (E : Type) [Fintype E] (R : Squared E), R.IsSquare → R.Perfect → R.order = 21 →
    R.Similar Figure430.rectangle

end Squared
end Xu.Tiling
