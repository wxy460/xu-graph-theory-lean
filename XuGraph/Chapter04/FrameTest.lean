import XuGraph.Chapter04.PackedTest

namespace Xu.Tiling.Frame
open Packed

def weightAt (w v i : ℕ) (p : Piece) :=
  let s := fastSlot p.s i
  let a := 2 * fastSlot p.x i + s
  let b := 2 * fastSlot p.y i + s
  s * (arm a (fastSlot w i) + arm b (fastSlot v i))

def ratio (w v : ℕ) (T : List Piece) (i : ℕ) :=
  10^24 * T.foldr (fun t z => weightAt w v i t + z) 0 / (fastSlot w i + fastSlot v i)^3

def checkFrame (n m lo hi w v : ℕ) (T : List Piece) :=
  T.length == n && screened m w v T && eqv m w v == 0 &&
    increasing lo hi ((List.range m).map (ratio w v T))

end Xu.Tiling.Frame
