import XuGraph.Chapter01.Cartesian

namespace Xu
section
namespace Boxes

def stitch : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | 1, p => p.map (·,0)
  | _+2, [] => []
  | r+2, x::t => (x,r+1)::(stitch (r+1) (x::t.reverse) ++ t.map (·,r+1))

def roundTrip {A : Type} [DecidableEq A] (adj : A → A → Bool) (p : List A) : Bool :=
  decide p.Nodup && (p.zipWith adj (p.drop 1 ++ p.take 1)).all id

def grid (n m : ℕ) := stitch m (List.range n)

def goodGrid (n m : ℕ) : Bool :=
  let p := grid n m
  p.length == n*m && p.all (fun (x,y) => x < n && y < m) &&
    roundTrip (fun (x,y) (u,v) =>
      (x == u && (y+1 == v || v+1 == y)) ||
      (y == v && ((x+1)%n == u || (u+1)%n == x))) p

def belt (n k : ℕ) : List ℕ :=
  let p := (List.range k).map (fun i => i ^^^ (i >>> 1))
  p ++ p.reverse.map (· + 2^(n-1))

def goodBelt (n k : ℕ) : Bool :=
  let p := belt n k
  p.length == 2*k && p.all (· < 2^n) && p.head? == some 0 && p.getLast? == some (2^(n-1)) &&
    roundTrip (fun i j => (List.range n).any (fun l => i ^^^ j == 2^l)) p

def sixSteps (b : ℕ) : List ℕ :=
  (List.range 6).map fun i => if b.testBit i then (i+3)%6 else 3*(i/3)+(i+1)%3

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem grid_ok : (List.range 6).all (fun i =>
    (List.range 6).all fun j => goodGrid (i+3) (j+1)) = true := by decide +kernel

theorem belt_ok : (List.range 4).all (fun i =>
    (List.range (2^(i+1)-1)).all fun j => goodBelt (i+2) (j+2)) = true := by decide +kernel

theorem six_ok : ((List.range 64).filter fun b => decide (sixSteps b).Nodup) = [0,63] := by
  decide +kernel

end Boxes

end
end Xu
