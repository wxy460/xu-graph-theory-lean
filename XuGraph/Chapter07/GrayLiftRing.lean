import XuGraph.Chapter07.GrayLiftFamily
import XuGraph.Chapter07.SemiTables

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


open Sum
open scoped Fin.CommRing

abbrev Place := Gray.Point ⊕ Gray.Line

def ring : Fin 8 → Fin 54 := ![0,27,9,37,12,30,3,36]

def position (i : Fin 8) : Place :=
  let k := ring i
  if k.val < 27 then inl (atTriple (triples.get (Fin.ofNat 27 k.val)))
  else inr (triples.get (Fin.ofNat 27 k.val))

theorem ring_edges (i : Fin 8) : Gray.graph.Adj (position i) (position (i+1)) := by
  fin_cases i
  all_goals first | exact (lr Gray.onLine _ _).mpr (by decide +kernel) |
    exact (rl Gray.onLine _ _).mpr (by decide +kernel)

theorem ring_nodes : Function.Injective position := by
  unfold Function.Injective
  decide +kernel

def trackSum (p : ℕ) : ℕ → Ledger Place p
  | 0 => 0
  | k+1 => trackSum p k + step p (position k) (position (k+1))

theorem follows (p k : ℕ) :
    here Gray.graph.Adj (position 0) (position k) (trackSum p k) := by
  induction k with
  | zero => simpa only [Nat.cast_zero] using
      (show here Gray.graph.Adj (position 0) (position 0) (trackSum p 0) from .refl)
  | succ k ih =>
    rw [Nat.cast_succ]
    exact ih.tail ⟨ring_edges _,rfl⟩

def first : Place × Place := (position 0,position 1)

theorem mark (i : Fin 8) (p : ℕ) :
    step p (position i) (position (i+1)) first = if i = 0 then 1 else 0 := by
  have n : ¬(i+1 = 0 ∧ i = 1) := by revert i;decide
  simp [step,first,ring_nodes.eq_iff,n]

theorem lap_mark (p : ℕ) : trackSum p 8 first = 1 := by
  have h (k : ℕ) : trackSum p (k+1) first =
      trackSum p k first + (if (k : Fin 8) = 0 then 1 else 0) := by
    rw [trackSum,Pi.add_apply,mark]
  iterate 8 rw [h]
  norm_num [trackSum]
  simp +decide

theorem round_trip (p k : ℕ) : here Gray.graph.Adj (position 0) (position 0)
    (k • trackSum p 8) ∧ (k • trackSum p 8) first = (k : ZMod p) := by
  have h : here Gray.graph.Adj (position 0) (position 0) (trackSum p 8) := follows p 8
  refine ⟨?_,by simp [lap_mark,nsmul_eq_mul]⟩
  induction k with
  | zero => rw [zero_smul]
  | succ k ih => rw [succ_nsmul]; exact join ih h

theorem period (p : ℕ) :
    p • trackSum p 8 = 0 ∧ ∀ k, 0 < k → k < p → k • trackSum p 8 ≠ 0 := by
  constructor
  · ext e; simp [nsmul_eq_mul]
  intro k i j e
  have a := (round_trip p k).2
  rw [e,Pi.zero_apply] at a
  have c := congrArg ZMod.val a
  rw [ZMod.val_zero,ZMod.val_natCast_of_lt j] at c
  exact i.ne c

def examples : List ℕ := [5,7,11,13]

theorem examples_checked :
    ∀ p ∈ examples, p.Prime ∧ 3 < p ∧ Attains (54 * p ^ 28) := by
  have i : ∀ p ∈ examples, p.Prime ∧ 3 < p := by decide +kernel
  intro p a
  obtain ⟨n,e⟩ := i p a
  haveI : Fact p.Prime := ⟨n⟩
  exact ⟨n,e,gray e⟩

end Lift

end Flags.Cubic

end
end Xu
