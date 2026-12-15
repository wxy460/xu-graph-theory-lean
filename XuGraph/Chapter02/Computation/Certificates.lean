import XuGraph.Chapter02.Computation.WordTests

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

theorem mono_eval (q : Polynomial ℕ) (h : n ≤ m) : q.eval n ≤ q.eval m := by
  induction q using Polynomial.induction_on with
  | C a => simp
  | add p q hp hq => simpa only [eval_add] using Nat.add_le_add hp hq
  | monomial k a _ =>
    simpa only [eval_mul,eval_C,eval_pow,eval_X] using
      Nat.mul_le_mul_left a (Nat.pow_le_pow_left h (k+1))

def splitAtSize (q : Polynomial ℕ) (n : ℕ) :=
  pick (n+1) (fun i => i + q.eval i = n)

theorem split_sound (q : Polynomial ℕ) (n : ℕ) :
    splitAtSize q (n + q.eval n) = n := by
  apply pick_spec (by omega)
  have t : StrictMono (fun i => i + q.eval i) :=
    fun _ _ h => Nat.add_lt_add_of_lt_of_le h (mono_eval q h.le)
  exact fun j _ => t.injective.eq_iff

theorem Num.splitAtSize (l : Num Γ u) (q : Polynomial ℕ) :
    Num Γ (fun x => Stack.splitAtSize q (u x)) := by
  apply l.succ.pickOf (R := fun x j => j + q.eval j = u x)
  intro B Δ r e j hj _
  exact (hj.add (hj.poly q)).equal (l.up e)

theorem np_of_check {L : Problem} (q : Polynomial ℕ) (verify : Word → Word → Prop)
    (algorithm : ∀ {A : Type} {Γ : Context A} {x y : A → Word}, Calc Γ x → Calc Γ y →
      Test Γ (fun a => verify (x a) (y a)))
    (correct : ∀ x, x ∈ L ↔ ∃ y : Word, y.length = q.eval x.length ∧ verify x y) : NP L := by
  let z (x : Word) := splitAtSize q x.length
  have a : Num original z := input.length.splitAtSize q
  refine ⟨q,{x | verify (x.take (z x)) (x.drop (z x))},
    Test.language (algorithm (input.take a) (input.drop a)),fun x => ?_⟩
  rw [correct]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have hz : z (x ++ y) = x.length := by simp [z,hy,split_sound]
  change verify x y ↔ verify ((x ++ y).take (z (x ++ y))) ((x ++ y).drop (z (x ++ y)))
  rw [hz,List.take_left,List.drop_left]


end

end Xu.Complexity.Stack
