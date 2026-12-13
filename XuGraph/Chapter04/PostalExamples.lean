import XuGraph.Chapter04.PostalCertificate

namespace Xu
open Finset DGraph
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace Figure423

def D : DGraph (Fin 5) (Fin 9) := ⟨inferInstance,
  fun i => #v[(0,1),(1,2),(2,3),(3,4),(4,1),(1,3),(4,2),(4,0),(0,2)][i]⟩

def w : Fin 9 → ℕ := ![1,3,4,2,5,6,3,2,2]
def n : Fin 9 → ℕ := ![0,0,2,3,0,0,0,1,0]
def π : Fin 5 → ℤ := ![0,1,-8,-4,-2]
def tour : List (Fin 9) := [0,1,2,3,4,5,3,6,2,3,7,8,2,3,7]

theorem totals : List.ofFn D.rho = [-1,0,2,1,-2] ∧ D.postalDemand = 3 ∧
    (∑ i, w i) = 28 ∧ (∑ i, n i * w i) = 16 ∧ (tour.map w).sum = 44 := by decide +kernel

theorem result :
    (D.postTable w).Optimal (D.postalPlan n) ∧
    (D.postTable w).BestUnbounded (internalArcs (Fin 5) (Fin 9)) (D.postalPlan n) ∧
    D.postalNet.value (D.postalPlan n) = 3 ∧ (D.postTable w).cost (D.postalPlan n) = 16 ∧
    ∃ p : D.DirectedWalk 0 0, p.edges = tour ∧ p.repeats = n ∧
      p.OptimalPost (fun e => ↑(w e)) ∧ p.pathWeight (fun e => (w e : ℝ)) = 44 := by
  have h := D.post_certificate 0 tour w n π (-8) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [totals.2.1,totals.2.2.2.1,totals.2.2.2.2] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Figure423

namespace Exercise463

def D : DGraph (Fin 6) (Fin 10) := ⟨inferInstance,
  fun i => #v[(0,1),(1,5),(5,4),(4,5),(5,3),(3,1),(3,2),(2,0),(0,4),(2,4)][i]⟩

def w : Fin 10 → ℕ := ![3,3,2,2,1,2,2,2,3,1]
def n : Fin 10 → ℕ := ![0,1,0,2,3,0,2,1,0,0]
def π : Fin 6 → ℤ := ![0,-8,-2,-4,-7,-5]
def tour : List (Fin 10) := [8,3,4,6,9,3,2,3,4,5,1,4,6,7,0,1,4,6,7]

theorem totals : List.ofFn D.rho = [-1,1,-1,-1,2,0] ∧ D.postalDemand = 3 ∧
    (∑ i, w i) = 21 ∧ (∑ i, n i * w i) = 16 ∧ (tour.map w).sum = 37 := by decide +kernel

theorem result :
    (D.postTable w).Optimal (D.postalPlan n) ∧
    (D.postTable w).BestUnbounded (internalArcs (Fin 6) (Fin 10)) (D.postalPlan n) ∧
    D.postalNet.value (D.postalPlan n) = 3 ∧ (D.postTable w).cost (D.postalPlan n) = 16 ∧
    ∃ p : D.DirectedWalk 0 0, p.edges = tour ∧ p.repeats = n ∧
      p.OptimalPost (fun e => ↑(w e)) ∧ p.pathWeight (fun e => (w e : ℝ)) = 37 := by
  have h := D.post_certificate 0 tour w n π (-8) 1
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [totals.2.1,totals.2.2.2.1,totals.2.2.2.2] at h
  norm_num only [Nat.cast_ofNat] at h
  exact h

end Exercise463
end Xu
