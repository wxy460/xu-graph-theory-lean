import XuGraph.Chapter06.DegreeScales

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

variable {J : V → Finset E} {x y : V}

theorem persist (X : ℕ → ℕ) (p : 0 < L)
    (h : ∀ i < 2*L, (4*L-1)*X i ≤ 4*L*X (i+1)) {i : ℕ} (l : i ≤ 2*L) :
    X 0 ≤ 2*X i := by
  have m (j : ℕ) (e : j ≤ 2*L) : 4*L*X 0 ≤ 4*L*X j + j*X 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      specialize ih (by omega)
      have b := h j e
      have a := congrArg (fun s => s * X j) (show 4*L-1+1 = 4*L by omega)
      by_cases u : X j ≤ X 0
      · nlinarith only [ih,b,u,a]
      · have v := Nat.mul_le_mul_left (4*L-1) (le_of_not_ge u)
        have c := congrArg (fun s => s * X 0) (show 4*L-1+1 = 4*L by omega)
        nlinarith only [b,v,c,Nat.zero_le (j*X 0)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*L by omega)
  nlinarith only [m i l,Nat.mul_le_mul_right (X 0) l]

theorem Large.step (a : Large n L r) (c : (J x).card = n) (l : t ≤ 2*L) :
    (atStep J x (limit n r) 0).card ≤ 2*(atStep J x (limit n r) t).card := by
  apply persist (fun i => (atStep J x (limit n r) i).card) a.pos _ l
  intro i m
  exact step_size (by rw [c]; exact (a.room m).1) (by rw [c]; exact (a.room m).2)

noncomputable def bands (J : V → Finset E) (x : V) (b L : ℕ) :=
  (range L).biUnion (fun i => atStep J x b (2*i+2))

theorem Large.many (a : Large n L r) (c : (J x).card = n) (s : Thin J) :
    L*(atStep J x (limit n r) 0).card ≤ 2*(bands J x (limit n r) L).card := by
  unfold bands
  rw [card_biUnion,Finset.mul_sum]
  · convert sum_le_sum (s := range L) (f := fun _ => (atStep J x (limit n r) 0).card)
      (g := fun i => 2*(atStep J x (limit n r) (2*i+2)).card)
      (fun i e => a.step c (by have := mem_range.mp e; omega)) using 1
    simp
  · intro i _ j _ h
    exact disjoint_left.mpr fun _ u v =>
      h (Raised.same s (atStep_iff.mp u) (atStep_iff.mp v)).2

theorem apart (s : Thin J) (h : x ≠ y) :
    Disjoint (bands J x b L) (bands J y b L) := by
  refine disjoint_left.mpr fun _ u v => ?_
  obtain ⟨i,_,a⟩ := mem_biUnion.mp u
  obtain ⟨j,_,d⟩ := mem_biUnion.mp v
  exact h (Raised.same s (atStep_iff.mp a) (atStep_iff.mp d)).1

end DegreeRace

end Xu.UGraph
