import XuGraph.Chapter07.CayleyBinaryCube
import XuGraph.Chapter07.BoxDirectedCycles

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

open Multiplicative
open scoped Fin.NatCast

def segment : Model (UGraph.pathGraph 1).Adj (Z 2) where
  steps := unitTwo
  label := ofAdd
  step i j := by
    change _ ↔ -i+j = 1
    revert i j
    unfold UGraph.Adj
    decide +kernel

def orientedPair : Model (DGraph.cycleGraph 1).Arc (Z 2) where
  steps := unitTwo
  label := ofAdd
  step i j := by
    change _ ↔ -i+j = 1
    rw [DGraph.ring_arc]
    revert i j
    decide +kernel

def forward (n : ℕ) : Model (DGraph.cycleGraph (n+2)).Arc (Z (n+3)) where
  steps := ⟨↑(addSteps ({1} : Finset (Fin (n+3)))),by exact ⟨ofAdd 1,mem_add.mpr (mem_singleton_self _)⟩,
    add_identity (by simp)⟩
  label := ofAdd
  step i j := (unit_edges n i j).1.symm.trans (arc _ _ _)

def both (n : ℕ) : Model (UGraph.cycleGraph (n+2)).Adj (Z (n+3)) where
  steps := ⟨↑(addSteps (Circulant.steps ({1} : Finset (Fin (n+3))))),by
    exact ⟨ofAdd 1,mem_add.mpr (by simp [Circulant.steps])⟩,
    steps_exclude (by simp)⟩
  label := ofAdd
  step i j := (unit_edges n i j).2.symm.trans (arc _ _ _)

abbrev prism (n : ℕ) := (UGraph.pathGraph 1).cartesian (UGraph.cycleGraph (n+2))
abbrev cylinder (n : ℕ) := (DGraph.cycleGraph 1).cartesian (DGraph.cycleGraph (n+2))

def prismModel (n : ℕ) : Model (prism n).Adj (Z 2 × Z (n+3)) :=
  undirected segment (both n)

def cylinderModel (n : ℕ) : Model (cylinder n).Arc (Z 2 × Z (n+3)) :=
  directed orientedPair (forward n)

theorem horizontal (n : ℕ) :
    (prismModel n).steps.carrier = {(ofAdd 1,1),(1,ofAdd 1),(1,ofAdd (-1))} := by
  rw [show (prismModel n).steps = pair unitTwo (both n).steps from rfl,pair_union]
  ext z
  simp [unitTwo,both,Circulant.steps,addSteps,Prod.ext_iff,and_or_left]

theorem forward_only (n : ℕ) :
    (cylinderModel n).steps.carrier = {(ofAdd 1,1),(1,ofAdd 1)} := by
  rw [show (cylinderModel n).steps = pair unitTwo (forward n).steps from rfl,pair_union]
  ext z
  simp [unitTwo,forward,addSteps,Prod.ext_iff,or_comm]

theorem reversible {n : ℕ} {z : Z 2 × Z (n+3)}
    (h : z ∈ (prismModel n).steps.carrier) : z⁻¹ ∈ (prismModel n).steps.carrier := by
  rw [horizontal] at *
  have p : ((ofAdd (1 : Fin 2))⁻¹ : Z 2) = ofAdd 1 :=
    congrArg ofAdd (by decide : -(1 : Fin 2) = 1)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl|rfl|rfl <;> simp [Prod.ext_iff,p]

theorem odd_length (n : ℕ) (h : Odd (n+3)) : ¬(cylinder n).Hamiltonian :=
  (Boxes.directed_counter (m := 0) (n := n+1) (Nat.coprime_two_left.mpr h)).2.2

theorem example720 : ¬(cylinder 2).Hamiltonian := odd_length 2 (by decide)

end Direct

end Cayley

end
end Xu
