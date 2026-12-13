import XuGraph.Chapter07.CayleySixOrbit
import Mathlib.Algebra.Group.TransferInstance

namespace Xu
open Subgroup MulAction
section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

namespace Six

abbrev Pair := Bool × Bool
abbrev Triple := Bool × Bool × Bool
abbrev Rows := Pair × Pair × Triple × Triple

def internal (t : Pair) (i : Fin 3) := if i = 0 then false else if i = 1 then t.1 else t.2

def between (t : Triple) (i : Fin 3) := if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

def entry (t : Rows) (b c : Bool) (i : Fin 3) : Bool :=
  if b then if c then internal t.2.1 i else between t.2.2.2 i
  else if c then between t.2.2.1 i else internal t.1 i

def table (t : Rows) (x y : Board) := entry t x.1 y.1 (y.2 - x.2)

def sign (s : Bool) (i : Fin 3) := if s then -i else i

def product (s : Bool) (x y : Board) : Board :=
  (xor x.1 y.1,x.2 + sign (s && x.1) y.2)

def inverse (s : Bool) (x : Board) : Board := (x.1,sign (s && x.1) (-x.2))

def unit : Board := (false,0)

abbrev groupLaw (s : Bool) : Group Board where
  mul := product s
  inv := inverse s
  one := unit
  one_mul := by revert s;decide +kernel
  mul_one := by revert s;decide +kernel
  mul_assoc := by revert s;decide +kernel
  inv_mul_cancel := by revert s;decide +kernel

def skew (k : Fin 3) : Board ≃ Board where
  toFun x := (x.1,x.2 + if x.1 then k else 0)
  invFun x := (x.1,x.2 - if x.1 then k else 0)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

def out (t : Rows) (b : Bool) := ∑ y, (table t (b,0) y).toNat
def into (t : Rows) (b : Bool) := ∑ y, (table t y (b,0)).toNat
def closed (t : Rows) (b : Bool) :=
  ∑ y, ∑ z, (table t (b,0) y && table t y z && table t z (b,0)).toNat

set_option synthInstance.maxSize 20000 in
set_option synthInstance.maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
set_option maxHeartbeats 2400000 in
theorem classify : ∀ t : Rows, out t false = out t true → into t false = into t true →
    closed t false = closed t true →
    ∃ (s : Bool) (k : Fin 3), ∀ x y : Board, table t (skew k x) (skew k y) =
      table t (skew k unit) (skew k (product s (inverse s x) y)) := by
  decide +kernel

end Six

end Cayley.Small

end
end Xu
