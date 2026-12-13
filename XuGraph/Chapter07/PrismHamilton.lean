import XuGraph.Chapter07.CayleyPrism

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

open Decision
open scoped Fin.NatCast

abbrev Column (n : ℕ) := Fin (n+3)
abbrev Site (n : ℕ) := Fin 2 × Column n

def parity (j : Column n) : Fin 2 := j.val
def start (j : Column n) : Site n := (parity j,j)
def finish (j : Column n) : Site n := (parity j+1,j)
def next (p : Site n) : Site n :=
  if p.1 = parity p.2 then (p.1+1,p.2) else (p.1,p.2+1)

theorem parity_next (h : Even (n+3)) (j : Column n) : parity (j+1) = parity j + 1 := by
  unfold parity
  rw [Fin.val_add,Fin.val_one,← Nat.cast_one (R := Fin 2),← Nat.cast_add]
  exact Fin.ext (Nat.mod_mod_of_dvd _ h.two_dvd)

theorem moves (p : Site n) : (cylinder n).Arc p (next p) := by
  apply (Boxes.torus_step _ _).mpr
  unfold next
  split
  · exact Or.inl rfl
  exact Or.inr rfl

theorem together (j : Column n) : next (start j) = finish j := by
  simp [next,start,finish]

theorem advance (h : Even (n+3)) (j : Column n) : next (finish j) = start (j+1) := by
  simp [next,start,finish,parity_next h]

theorem every_column (h : Even (n+3)) (j k : Column n) : Follow next (start j) (start k) := by
  have a : (DGraph.cycleGraph (n+2)).Strong :=
    (DGraph.diameter_finite _).mp (by rw [DGraph.cycle_diameter];exact WithTop.coe_ne_top)
  have b := a j k
  induction b with
  | refl => exact .refl
  | @tail u v _ e ih =>
    obtain rfl := (DGraph.ring_arc _ _).mp e
    exact (ih.tail (together _)).tail (advance h _)

theorem locations (p : Site n) : p = start p.2 ∨ p = finish p.2 := by
  have z (i j : Fin 2) : i = j ∨ i = j+1 := by revert i j; decide
  rcases z p.1 (parity p.2) with t|t
  · exact Or.inl (Prod.ext t rfl)
  exact Or.inr (Prod.ext t rfl)

theorem tour (h : Even (n+3)) : Runs (cylinder n).Arc next := by
  refine ⟨fun a b => ?_,moves⟩
  have i : ∃ j, Follow next a (start j) := by
    rcases locations a with e|e
    · refine ⟨a.2,?_⟩
      exact (congrArg (Follow next a) e).mp .refl
    exact ⟨a.2+1,.single ((congrArg next e).trans (advance h _))⟩
  obtain ⟨j,k⟩ := i
  have s := k.trans (every_column h j b.2)
  rcases locations b with e|e
  · exact (show start b.2 = b from e.symm) ▸ s
  exact s.tail ((together b.2).trans e.symm)

theorem cycle_iff (n : ℕ) : (cylinder n).Hamiltonian ↔ Even (n+3) :=
  ⟨fun q => Nat.not_odd_iff_even.mp fun r => odd_length n r q,
    fun h => (Decision.directed _).mpr (tour h).tour⟩

end Direct

end Cayley

end
end Xu
