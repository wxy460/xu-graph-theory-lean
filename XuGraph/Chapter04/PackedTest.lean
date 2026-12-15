import XuGraph.Chapter04.PackedSignal

namespace Xu.Tiling.Packed

def hit (m x y a b : ℕ) := ((eqv m a x &&& eqv m b y &&& high m) >>> 15)

def tally (T : List Piece) (m x y : ℕ) (f g : Piece → ℕ) :=
  T.foldr (fun t k => hit m x y (f t) (g t) + k) 0

def testAt (m w h : ℕ) (T : List Piece) (x y : ℕ) :=
  let a := tally T m x y Piece.x Piece.y
  let b := tally T m x y Piece.r Piece.b
  let c := tally T m x y Piece.r Piece.y
  let d := tally T m x y Piece.x Piece.b
  a+b+hit m x y 0 h+hit m x y w 0 == c+d+hit m x y 0 0+hit m x y w h

def outside (m l r t b : ℕ) (p : Piece) :=
  leq m r p.x ||| leq m b p.y ||| leq m p.r l ||| leq m p.b t

def inside (m l r t b : ℕ) (p : Piece) :=
  leq m l p.x &&& leq m t p.y &&& leq m p.r r &&& leq m p.b b

def cut (m l r t b : ℕ) (p : Piece) :=
  (outside m l r t b p ||| inside m l r t b p) ^^^ high m

def positioned (m : ℕ) (p q : Piece) :=
  leq m p.x q.x &&& leq m p.y q.y &&& leq m p.r q.r &&& leq m p.b q.b

def full (m w h : ℕ) (p q : Piece) :=
  eqv m p.x 0 &&& eqv m p.y 0 &&& eqv m q.r w &&& eqv m q.b h

def boxes (m w h : ℕ) (T : List Piece) (p q : Piece) :=
  let small := positioned m p q &&& (full m w h p q ^^^ high m)
  let bl := existsOn T (fun i => eqv m i.x p.x &&& eqv m i.b q.b)
  let tr := existsOn T (fun i => eqv m i.y p.y &&& eqv m i.r q.r)
  let crossed := existsOn T (cut m p.x q.r p.y q.b)
  small == 0 || (small &&& bl) == 0 || (small &&& bl &&& tr) == 0 ||
    (small &&& bl &&& tr &&& (crossed ^^^ high m)) == 0

def packedAt (m w h : ℕ) (p : Piece) :=
  fits m p.x && fits m p.y && fits m p.s && eqv m p.s 0 == 0 &&
    leq m p.r w == high m && leq m p.b h == high m

def allCorners (m w h : ℕ) (T : List Piece) :=
  let chk := testAt m w h T
  chk 0 0 && chk w 0 && chk 0 h && chk w h &&
    T.all (fun i => chk i.x i.y && chk i.x i.b && chk i.r i.y && chk i.r i.b)

def screened (m w h : ℕ) (T : List Piece) :=
  (fits m w && eqv m w 0 == 0) && (fits m h && eqv m h 0 == 0) &&
    T.all (packedAt m w h) &&
    decide (T.map Piece.s).Nodup && allCorners m w h T &&
    T.all (fun p => T.all fun q => p.s == q.s || (eqv m p.s q.s == 0 && boxes m w h T p q))

def arm (x w : ℕ) := (x-w) ^ 2 + (w-x) ^ 2

def weight (w i : ℕ) (p : Piece) :=
  let s := fastSlot p.s i
  let a := 2 * fastSlot p.x i + s
  let b := 2 * fastSlot p.y i + s
  s * (arm a (fastSlot w i) + arm b (fastSlot w i))

def score (w : ℕ) (T : List Piece) (i : ℕ) :=
  10^24 * T.foldr (fun t z => weight w i t + z) 0 / (fastSlot w i)^3

def increasing (lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | a :: t => decide (lo ≤ a) && decide (a < hi) && increasing (a+1) hi t

def check (n m lo hi w : ℕ) (T : List Piece) :=
  T.length == n && screened m w w T && increasing lo hi ((List.range m).map (score w T))

end Xu.Tiling.Packed
