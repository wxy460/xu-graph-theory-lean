import XuGraph.Chapter02.DijkstraLabels
import Mathlib.Data.Matrix.Basic

namespace Xu
open Finset
variable {V E W : Type*} [AddCommMonoid W] [LinearOrder W]

namespace DGraph
variable (D : DGraph V E) (w : E → W)

def IsDistanceMatrix (A : Matrix V V (WithTop W)) :=
  ∀ x y, (A x y = ⊤ ↔ ¬ D.Reaches x y) ∧ ∀ t : W, A x y = t ↔ D.HasDistance w x y t

def WeightedDiameter (d : WithTop W) :=
  ∃ A, D.IsDistanceMatrix w A ∧ IsGreatest (Set.range fun p : V × V => A p.1 p.2) d

theorem matrix_unique {A B : Matrix V V (WithTop W)} (a : D.IsDistanceMatrix w A)
    (b : D.IsDistanceMatrix w B) : A = B := by
  ext i j
  cases h : A i j with
  | top => exact ((b i j).1.mpr ((a i j).1.mp h)).symm
  | coe t => exact ((b i j).2 t |>.mpr (((a i j).2 t).mp h)).symm

theorem diameter_unique {d e : WithTop W} (p : D.WeightedDiameter w d)
    (q : D.WeightedDiameter w e) : d = e := by
  obtain ⟨A,a,h⟩ := p
  obtain ⟨B,b,g⟩ := q
  rw [D.matrix_unique w a b] at h
  exact h.unique g

variable [DecidableEq V] [DecidableEq E] [Fintype V] (es : List E)

def shortestMatrix : Matrix V V (WithTop W) := Matrix.of fun x y => D.distanceRow w es x y

def maximumDistance :=
  haveI := D.vertices
  (univ : Finset (V × V)).sup' univ_nonempty fun p => D.shortestMatrix w es p.1 p.2

variable [IsOrderedCancelAddMonoid W]

theorem matrix_correct (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) :
    D.IsDistanceMatrix w (D.shortestMatrix w es) :=
  fun x y => ⟨D.row_infinite w es x all pos y,D.row_distance w es x all pos y⟩

theorem diameter_correct (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) :
    D.WeightedDiameter w (D.maximumDistance w es) := by
  haveI := D.vertices
  refine ⟨_,D.matrix_correct w es all pos,?_,?_⟩
  · obtain ⟨p,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun p : V × V => D.shortestMatrix w es p.1 p.2)
    exact ⟨p,eq.symm⟩
  rintro _ ⟨p,rfl⟩
  exact le_sup' (fun q : V × V => D.shortestMatrix w es q.1 q.2) (mem_univ p)

theorem complete_row (all : ∀ e, e ∈ es) (pos : ∀ e, 0 ≤ w e) (r : V) (d : V → W)
    (row : ∀ v, D.distanceRow w es r v = d v) :
    D.ShortestOutTree w r (D.shortestRun w es r).tree.chosen d := by
  have g (v) := (D.row_distance w es r all pos v (d v)).mp (row v)
  have t := D.dijkstra_correct w es r all pos (fun v => by
    obtain ⟨p,_,_⟩ := g v
    exact p.reach)
  exact (funext (fun v => D.has_distance_unique w (D.distances_of_tree w t v) (g v))) ▸ t

end DGraph
end Xu
