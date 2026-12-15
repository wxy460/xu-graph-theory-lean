import XuGraph.Chapter07.CliqueArithmetic

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

def fq4 : Rules 4 where
  plus := ![![0,1,2,3],
    ![1,0,3,2],
    ![2,3,0,1],
    ![3,2,1,0]]
  times := ![![0,0,0,0],
    ![0,1,2,3],
    ![0,2,3,1],
    ![0,3,1,2]]
  neg := id
  inverse := ![0,1,3,2]

set_option maxHeartbeats 4000000 in
theorem field4 : fq4.Valid := by decide +kernel

def fq8 : Rules 8 where
  plus := ![![0,1,2,3,4,5,6,7],
    ![1,0,3,2,5,4,7,6],
    ![2,3,0,1,6,7,4,5],
    ![3,2,1,0,7,6,5,4],
    ![4,5,6,7,0,1,2,3],
    ![5,4,7,6,1,0,3,2],
    ![6,7,4,5,2,3,0,1],
    ![7,6,5,4,3,2,1,0]]
  times := ![![0,0,0,0,0,0,0,0],
    ![0,1,2,3,4,5,6,7],
    ![0,2,4,6,3,1,7,5],
    ![0,3,6,5,7,4,1,2],
    ![0,4,3,7,6,2,5,1],
    ![0,5,1,4,2,7,3,6],
    ![0,6,7,1,5,3,2,4],
    ![0,7,5,2,1,6,4,3]]
  neg := id
  inverse := ![0,1,5,6,7,2,3,4]

set_option maxHeartbeats 4000000 in
theorem field8 : fq8.Valid := by decide +kernel

def fq9 : Rules 9 where
  plus := ![![0,1,2,3,4,5,6,7,8],
    ![1,2,0,4,5,3,7,8,6],
    ![2,0,1,5,3,4,8,6,7],
    ![3,4,5,6,7,8,0,1,2],
    ![4,5,3,7,8,6,1,2,0],
    ![5,3,4,8,6,7,2,0,1],
    ![6,7,8,0,1,2,3,4,5],
    ![7,8,6,1,2,0,4,5,3],
    ![8,6,7,2,0,1,5,3,4]]
  times := ![![0,0,0,0,0,0,0,0,0],
    ![0,1,2,3,4,5,6,7,8],
    ![0,2,1,6,8,7,3,5,4],
    ![0,3,6,2,5,8,1,4,7],
    ![0,4,8,5,6,1,7,2,3],
    ![0,5,7,8,1,3,4,6,2],
    ![0,6,3,1,7,4,2,8,5],
    ![0,7,5,4,2,6,8,3,1],
    ![0,8,4,7,3,2,5,1,6]]
  neg := ![0,2,1,6,8,7,3,5,4]
  inverse := ![0,1,2,6,5,4,3,8,7]

set_option maxHeartbeats 4000000 in
theorem field9 : fq9.Valid := by decide +kernel

end Double

end Replacement

end
end Xu
