import XuGraph.Chapter04.LevelSections
import XuGraph.Chapter04.PackedDigit

namespace Xu.Tiling.LevelSearch
namespace Quick
open Packed

def pos (n i j : ℕ) := 65536^((2*n+1)*i + (n-j))

def flow (cross : Bool) (n : ℕ) (e : Arc) :=
  if cross then pos n e.1 e.2 + pos n e.2 e.1 else pos n e.1 e.1 + pos n e.2 e.2

def incoming (e : Arc) := 65536^e.2

structure Board where
  links : List Arc
  count : ℕ
  degree : ℕ
  diag : ℕ
  adj : ℕ

def make (n : ℕ) (t : List Arc) : Board :=
  ⟨t,t.length,(t.map incoming).sum,(t.map (flow false n)).sum,(t.map (flow true n)).sum⟩

def Board.join (p q : Board) : Board :=
  ⟨p.links++q.links,p.count+q.count,p.degree+q.degree,p.diag+q.diag,p.adj+q.adj⟩

def menu (n i a b : ℕ) :=
  ((row n i).sublists.filter (fun l => decide (a ≤ l.length ∧ l.length ≤ b))).map (make n)

def descend (m n r : ℕ) : ℕ → ℕ → ℕ → Board → List Board
  | _, 0, _, t => if t.count == m && decide (r ≤ fastSlot t.degree n) then [t] else []
  | i,k+1,d,t =>
    let u := fastSlot t.degree i
    let a := if i == 0 then r else max (3-u) 1
    let b := min (m-(t.count+n-(i+1))) (2*m-(t.count+(d+u)+3*(n-(i+1))+r))
    if (i != 0 && u == 0) || decide (b < a) then []
    else (menu n i a b).flatMap (fun q => descend m n r (i+1) k (d+u) (t.join q))

def initial (n i : ℕ) (t : List Arc) :=
  ((t.filter fun e => decide (e.2 < i)).length,make n t)

def collect (m n r i j h : ℕ) :=
  ((sections m n r i j).take h).flatMap (fun t =>
    descend m n r i (n-i) (initial n i t).1 (initial n i t).2)

def mask (n : ℕ) := (List.range n).foldr
  (fun i a => if i == 0 then a else (65535*pos n i 0) ||| a) 0

def clean (n c : ℕ) := c &&& spread 2047 (n+1)

def values (n z : ℕ) := (List.range (n+1)).map fun i => (fastSlot z i : ℤ)

def valid (keep : Bands → Bool) (n : ℕ) (p : Board) (c : ℕ) :=
  let z := clean n c
  let j := (c >>> 12) &&& 15
  fastSlot z 0 == 0 && fastSlot z n != 0 &&
    ((p.adj*z) &&& mask n) == ((p.diag*z) &&& mask n) &&
    ((decide (j < n) && decide (fastSlot z (j+1) ≤ fastSlot z j)) ||
      repeatGap p.links (values n z) || keep (bands n p.links (values n z)))

def tested (keep : Bands → Bool) (n : ℕ) : List Board → ℕ → Bool
  | [], c => c == 0
  | p::l, c => valid keep n p c && tested keep n l (c >>> (16*(n+1)))

end Quick
end Xu.Tiling.LevelSearch
