import XuGraph.Chapter04.AxisStamp
import XuGraph.Chapter04.TileTransfer
import XuGraph.Chapter04.TileTemplate

namespace Xu.Tiling.LevelSearch.AxisIndex
open Finset
variable {a b : Bands} {i j k m n c d : ℕ}


def block (c j : ℕ) := (c >>> (16*j)) &&& 65535

def fetch (c s : ℕ) :=
  (c >>> (48+5*((s*block c 2 % 65521)%64))) &&& 31

def sample (c j : ℕ) : Piece :=
  ⟨block c (23+3*j),block c (24+3*j),block c (25+3*j)⟩

def row (n c : ℕ) : Template n :=
  ⟨block c 0,block c 1,fun i => sample c i.val⟩

def agrees (n c : ℕ) (wide flip : Bool) (v : ℤ × ℤ) :=
  let j := fetch c v.2.toNat
  let t := sample c j
  let h := block c (if wide then 1 else 0)
  decide (j < n) && (t.s : ℤ) == v.2 &&
    ((if wide then t.y else t.x : ℕ) : ℤ) == (if flip then h-v.1-v.2 else v.1)

def fits (n c : ℕ) (wide : Bool) (b : Bands) :=
  (block c (if wide then 0 else 1) : ℤ) == b.width &&
  (block c (if wide then 1 else 0) : ℤ) == b.height &&
  (b.intervals.all (agrees n c wide false) || b.intervals.all (agrees n c wide true))

structure Index where
  schedule : ℕ → ℕ
  codes : ℕ → ℕ

def base (t : ℕ) := t >>> 12
def rows (t : ℕ) := t &&& 63
def cols (t : ℕ) := (t >>> 6) &&& 63
def slot (t i j : ℕ) := base t + cols t * i + j

def useRow (n m : ℕ) (I : Index) (p : Bands) (t : ℕ) :=
  (List.range (rows t)).any fun i => (List.range (cols t)).all fun j =>
    decide (slot t i j < m) && fits n (I.codes (slot t i j)) true p

def useCol (n : ℕ) (I : Index) (p : Bands) (t : ℕ) :=
  (List.range (cols t)).any fun j => (List.range (rows t)).all fun i =>
    fits n (I.codes (slot t i j)) false p

def allow (n m : ℕ) (I : Index) (p : Bands) :=
  let t := I.schedule (stamp p)
  if decide (p.height < p.width) then useRow n m I p t
  else decide (p.width < p.height) && useCol n I p t

theorem select {I : Index} (ha : positive a) (hb : positive b)
    (h : compatible a b) (g : compatible b a) (u : a.height ≤ a.width) (v : b.width ≤ b.height)
    (p : allow n m I a) (q : allow n m I b) :
    ∃ i : Fin m, fits n (I.codes i) true a ∧ fits n (I.codes i) false b := by
  simp only [allow,decide_eq_true_eq,signature ha hb h g u v] at p q
  rw [if_neg (not_lt.mpr v)] at q
  split at p
  · simp only [useRow,List.any_eq_true,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at p
    simp only [useCol,Bool.and_eq_true,List.any_eq_true,List.all_eq_true] at q
    obtain ⟨i,hi,gi⟩ := p
    obtain ⟨j,hj,gj⟩ := q.2
    exact ⟨⟨_,(gi j hj).1⟩,(gi j hj).2,gj i hi⟩
  rw [Bool.and_eq_true,decide_eq_true_eq] at p
  exact ((not_lt.mpr u) p.1).elim

end Xu.Tiling.LevelSearch.AxisIndex
