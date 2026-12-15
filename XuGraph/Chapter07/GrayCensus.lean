import XuGraph.Chapter07.GrayMinimum

namespace Xu
open Finset
section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}
variable {J : Type} {H : Type} [Group H] {w : Wiring I m n} {α : K ≃* H} {f₀ : I → K} {f₁ : I → H}
variable {N : ℕ} {W₀ : Wiring (Fin N) m n} {pool : Kind → List K}
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

namespace Census

structure Reason where
  separate : Bool
  rowMap : List ℕ
  perm : List ℕ
  shifts : List ℕ

structure Block where
  number : ℕ
  group : ℕ
  slots : List (List ℕ)
  options : List (List ℕ)
  compareRows : List (ℕ × ℕ × ℕ)
  remaining : List (List ℕ)
  proofs : List Reason
  passed : Bool

def encode (elems : List K) (code : K → ℕ) : Witness (Fin N) K → Reason
  | .split f _ => ⟨true,[],(elems.filter f).map code,[]⟩
  | .swap π σ d => ⟨false,List.ofFn (fun i => (π i).val),elems.map (code ∘ σ),List.ofFn (code ∘ d)⟩

def showSlot (e : Letter m n) : List ℕ :=
  [((e.seat false).map (·+1)).getD 0,((e.seat true).map (·+1)).getD 0]

def encodeAll [DecidableEq K] (number group : ℕ) (elems : List K) (code : K → ℕ)
    (w : Wiring (Fin N) m n) (pool : Fin N → List K) (tests : List (Duel (Fin N)))
    (keep : List (List K)) (proofs : List (Witness (Fin N) K)) : Block :=
  ⟨number,group,List.ofFn (showSlot ∘ w.letter),List.ofFn (fun i => (pool i).map code),
    tests.map (fun (a,b,c) => (a,b.val,c.val)),keep.map (List.map code),proofs.map (encode elems code),
    keep.all (fun l => l.length == N && !(clashes w.toLayout tests (unpack l)) &&
      (List.finRange N).all (fun i => decide (unpack l i ∈ pool i)))⟩

def from9 (b : ℕ) {w : Wiring (Fin N) m n} {tests : List (Duel (Fin N))}
    {keep : List (List (Phase 9))} (_ : runTest w P9 tests keep = true)
    (proofs : List (Witness (Fin N) (Phase 9))) :=
  encodeAll b 9 ((List.finRange 9).map fun i => Multiplicative.ofAdd i) (fun x => x.toAdd.val)
    w (P9 ∘ w.code) tests keep proofs

def from5 (b : ℕ) {w : Wiring (Fin N) m n} {tests : List (Duel (Fin N))}
    {keep : List (List (Phase 5))} {i : Fin N} {v : Phase 5} (_ : trial w P5 i v tests keep = true)
    (proofs : List (Witness (Fin N) (Phase 5))) :=
  encodeAll b 5 ((List.finRange 5).map fun i => Multiplicative.ofAdd i) (fun x => x.toAdd.val)
    w (choicesAt w P5 i v) tests keep proofs

def fromPlane (b : ℕ) {w : Wiring (Fin N) m n} {tests : List (Duel (Fin N))}
    {keep : List (List Plane)} {i : Fin N} {v : Plane} (_ : trial w P33 i v tests keep = true)
    (proofs : List (Witness (Fin N) Plane)) :=
  encodeAll b 33 ((List.finRange 3).flatMap fun y => (List.finRange 3).map fun x => pair3 x y)
    (fun x => x.1.toAdd.val + 3*x.2.toAdd.val) w (choicesAt w P33 i v) tests keep proofs

def all : List Block :=
  [from9 0 test0_9 reasons0_9,
   fromPlane 0 test0_33 reasons0_33,
   from9 1 test1_9 [],
   fromPlane 1 test1_33 reasons1_33,
   from9 2 test2_9 [],
   fromPlane 2 test2_33 [],
   from9 3 test3_9 [],
   fromPlane 3 test3_33 [],
   from9 4 test4_9 reasons4_9,
   fromPlane 4 test4_33 reasons4_33,
   from9 5 test5_9 reasons5_9,
   fromPlane 5 test5_33 reasons5_33,
   from9 6 test6_9 [],
   fromPlane 6 test6_33 [],
   from9 7 test7_9 [],
   fromPlane 7 test7_33 [],
   from5 8 test8_5 reasons8_5,
   from5 9 test9_5 [],
   from5 10 test10_5 [],
   from5 11 test11_5 reasons11_5,
   from5 12 test12_5 [],
   from5 13 test13_5 []]

def Block.ok (b : Block) :=
  b.passed && b.remaining.length == b.proofs.length && decide b.remaining.Nodup &&
    b.options.all (fun t => decide t.Nodup)

def Block.total (b : Block) := (b.options.map List.length).prod

theorem checked : all.length = 22 ∧ all.all Block.ok = true ∧ (all.map Block.total).sum = 5298 ∧
    (all.flatMap Block.remaining).length = 48 ∧
    ((all.flatMap Block.proofs).filter Reason.separate).length = 10 ∧
    ((all.flatMap Block.proofs).filter (fun t => !t.separate)).length = 38 := by
  decide +kernel

end Census

end Flags.Cubic

end
end Xu
