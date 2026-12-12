import XuGraph.Chapter01.HamiltonSearch
import XuGraph.Chapter01.GirthFive

namespace Xu.Hamilton
open SimpleGraph UGraph

def petNeighbors (v : Bool × Fin 5) : List (Bool × Fin 5) :=
  if v.1 then [(true,v.2+2),(true,v.2+3),(false,v.2)]
  else [(false,v.2+1),(false,v.2+4),(true,v.2)]

set_option maxHeartbeats 1000000 in
theorem pet_adj : ∀ a b, b ∈ petNeighbors a ↔ petersen.Adj a b := by
  unfold UGraph.Adj
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem pet_search : search petNeighbors (false,0) 10 (false,0) [] = false := by
  decide +kernel

theorem petersen_nonhamiltonian : petersen.NonHamiltonian := by
  intro h
  have m := (cycle_search (G := petersen) (by decide) pet_adj (false,0)).mpr h
  exact Bool.noConfusion (pet_search.symm.trans m)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem pet_paths : ∀ a b, a ≠ b → b ∉ petNeighbors a → search petNeighbors b 9 a [a] = true := by
  decide +kernel

theorem petersen_maximal : MaximalNonHamiltonian (petersen.toSimpleGraph petersen_girth.1) :=
  maximal_by_search (by decide) pet_adj (false,0) pet_search pet_paths

def tietzeNeighbors : Fin 12 → List (Fin 12) :=
  ![[1,10,11],[0,2,6],[1,3,7],[2,4,8],[3,9,10],[7,8,11],
    [1,8,9],[2,5,9],[3,5,6],[4,6,7],[0,4,11],[0,5,10]]

def tietze : SimpleGraph (Fin 12) where
  Adj a b := b ∈ tietzeNeighbors a
  symm := by change ∀ ⦃a b⦄, b ∈ tietzeNeighbors a → a ∈ tietzeNeighbors b;decide +kernel
  loopless := ⟨by decide +kernel⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem tietze_search : search tietzeNeighbors 0 12 0 [] = false := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem tietze_paths : ∀ a b, a ≠ b → b ∉ tietzeNeighbors a →
    search tietzeNeighbors b 11 a [a] = true := by decide +kernel

theorem tietze_maximal : MaximalNonHamiltonian tietze :=
  maximal_by_search (by decide) (fun _ _ => Iff.rfl) 0 tietze_search tietze_paths

end Xu.Hamilton
