import XuGraph.Chapter07.PrismWalk
import XuGraph.Chapter07.BoxTours

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

def number (p : Site n) := p.1.val*(n+3) + p.2.val

theorem number_lt (p : Site n) : number p < 2*(n+3) := by
  have s := Nat.mul_le_mul_right (n+3) (show p.1.val ≤ 1 by omega)
  unfold number
  omega

theorem unique (p q : Site n) (d : number p = number q) : p = q := by
  have a : p.1.val = 0 ∨ p.1.val = 1 := by omega
  have b : q.1.val = 0 ∨ q.1.val = 1 := by omega
  unfold number at d
  apply Prod.ext <;> apply Fin.ext <;>
    rcases a with a|a <;> rcases b with b|b <;> simp [a,b] at d <;> omega

def steps (a : Site n) := [number a,number (swapBit a),number (clock a),number (back a)]

def board (n : ℕ) := (List.finRange 2).flatMap fun i =>
  (List.finRange (n+3)).map fun j => steps (n := n) (i,j)

def snake (n : ℕ) := (List.finRange (n+3)).flatMap fun j =>
  [number (start j),number (finish j)]

def around (n : ℕ) := (List.range (n+3)) ++ ((List.range (n+3)).reverse.map (·+(n+3)))

theorem line_read (p : Site n) : steps p ∈ board n := by
  rcases p with ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩

theorem read_step (p q : Site n) :
    (number q ∈ (steps p).tail.take 2 ↔ (cylinder n).Arc p q) ∧
    (number q ∈ (steps p).tail ↔ (prism n).Adj p q) := by
  have h (x y : Site n) : number x = number y ↔ x = y := ⟨unique x y,congrArg _⟩
  simp [steps,h,one_direction,two_directions]

def stepOK (n : ℕ) (d : Bool) (i j : ℕ) : Bool :=
  (board n).any (fun l => l.head? == some i && (l.tail.take (if d then 2 else 3)).contains j)

def check (n : ℕ) : Bool :=
  let a := around n
  let s := snake n
  ((board n).filterMap List.head? == List.range (2*(n+3))) &&
    a.length == 2*(n+3) && s.length == 2*(n+3) &&
    Boxes.roundTrip (stepOK n false) a && decide s.Nodup &&
    (s.zipWith (stepOK n true) (s.drop 1)).all id &&
    stepOK n true (s.getLast?.getD 0) (if (n+3)%2 == 0 then 0 else n+3) &&
    (Boxes.roundTrip (stepOK n true) s == ((n+3)%2 == 0))

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000 in
theorem checked : (List.range 8).all check = true := by decide +kernel

end Direct

end Cayley

end
end Xu
