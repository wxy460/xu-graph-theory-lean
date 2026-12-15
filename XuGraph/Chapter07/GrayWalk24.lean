import XuGraph.Chapter07.GrayWireCases

namespace Xu
open Finset
open scoped Classical
section
namespace Flags.Cubic
set_option maxHeartbeats 1600000

namespace Sample24

abbrev Pieces := Fin 4 × Multiplicative (ZMod 9)

def vector : Fin 4 → Multiplicative (ZMod 9) :=
  ![Multiplicative.ofAdd 1,Multiplicative.ofAdd 3,Multiplicative.ofAdd 3,1]

def step := wires0.moves vector

def node (s : Bool) (i : Pieces) : ℕ :=
  let g := i.2.toAdd.val
  if s then if i.1 = 1 then 9 + g % 3 else if i.1 = 0 then (g + 1) % 9 else g
  else if i.1 = 2 then 9 + g % 3 else g

def key (i : Pieces) : ℕ := 9*i.1.val + i.2.toAdd.val

def edge (i : Fin 4) (j : Fin 9) : Pieces := (i,Multiplicative.ofAdd j)

theorem checked : ∀ i : Fin 4, ∀ j : Fin 9, ∀ s : Bool,
    let x := edge i j
    let y := step s x false
    let z := step s x true
    node s x = node s y ∧ node s x = node s z ∧
    key x ≠ key y ∧ key x ≠ key z ∧ key y ≠ key z := by decide +kernel

def returns (i : Fin 4) := tally step 6 false (edge i 0) (edge i 0)

theorem count : ∀ i, returns i = ![2,4,4,2] i := by decide +kernel

theorem excluded {V W : Type} [Finite V] [Finite W] {R : V → W → Prop} (h : Board R) :
    ¬ Plays R step := by
  intro k
  have b : returns 0 = returns 1 := k.return_count h _ _ _ _
  rw [count,count] at b
  contradiction

end Sample24

end Flags.Cubic

end
end Xu
