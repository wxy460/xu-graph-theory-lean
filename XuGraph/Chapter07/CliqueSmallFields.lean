import XuGraph.Chapter07.CliqueArithmetic

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

def fq2 : Rules 2 where
  plus := (· + ·)
  times := (· * ·)
  neg := Neg.neg
  inverse := ![0,1]

set_option maxHeartbeats 4000000 in
theorem field2 : fq2.Valid := by decide +kernel

def fq3 : Rules 3 where
  plus := (· + ·)
  times := (· * ·)
  neg := Neg.neg
  inverse := ![0,1,2]

set_option maxHeartbeats 4000000 in
theorem field3 : fq3.Valid := by decide +kernel

def fq5 : Rules 5 where
  plus := (· + ·)
  times := (· * ·)
  neg := Neg.neg
  inverse := ![0,1,3,2,4]

set_option maxHeartbeats 4000000 in
theorem field5 : fq5.Valid := by decide +kernel

def fq7 : Rules 7 where
  plus := (· + ·)
  times := (· * ·)
  neg := Neg.neg
  inverse := ![0,1,4,5,2,3,6]

set_option maxHeartbeats 4000000 in
theorem field7 : fq7.Valid := by decide +kernel

def fq11 : Rules 11 where
  plus := (· + ·)
  times := (· * ·)
  neg := Neg.neg
  inverse := ![0,1,6,4,3,9,2,8,7,5,10]

set_option maxHeartbeats 4000000 in
theorem field11 : fq11.Valid := by decide +kernel

end Double

end Replacement

end
end Xu
