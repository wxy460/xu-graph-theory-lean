import XuGraph.Chapter02.Computation.Frames

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}
open Turing
variable {M : FinTM2}
variable {h : Word → Word} (a : TM2ComputableInPolyTime id id h)
attribute [local instance] FinTM2.ΛFin FinTM2.kFin FinTM2.σFin

def capacity (n : ℕ) := n + a.time.eval n * width a.tm

theorem history_fits {x : Word} (l : x.length ≤ n) {t : ℕ} (e : t ≤ a.time.eval n) :
    fits (capacity a n) (observeCfg a.tm (history a x t)) := by
  intro i hi k
  exact List.getElem?_eq_none ((history_length a l t k).trans
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ e) n).trans hi))

theorem capacity_num (l : Num Γ u) : Num Γ (fun x => capacity a (u x)) :=
  l.add ((l.poly a.time).mul (.const _))

variable [∀ k, Fintype (a.tm.Γ k)]

def readTime (n : ℕ) (w : Valuation) (t : ℕ) :=
  frame a.tm w (capacity a n) t

def Legal (n : ℕ) (s : Stream) (w : Valuation) :=
  sameRows (capacity a n) (readTime a n w 0) (start a.tm a.inputAlphabet s) ∧
  ∀ t < a.time.eval n, sameRows (capacity a n) (readTime a n w (t+1))
    (advance (readTime a n w t))

theorem legal_clauses {s : A → Valuation → Stream} (l : Num Γ u) (o : See Γ s) :
    Clauses Γ (fun x w => Legal a (u x) (s x (past w)) w) := by
  let z := capacity_num a l
  apply Clauses.and
  · apply clauses_same z
    · intro B Δ r e
      exact visible_frame (z.up e) (.const 0)
    · intro B Δ r e
      exact see_start _ _ (fun h => (o e h).past)
  apply (l.poly a.time).allClauses (R := fun x t w => sameRows (capacity a (u x))
    (readTime a (u x) w (t+1)) (advance (readTime a (u x) w t)))
  intro B Δ r e t ht _
  apply clauses_same (z.up e)
  · intro C Θ f d
    exact visible_frame (z.up (e.trans d)) (ht.succ.up d)
  · intro C Θ f d
    exact (visible_frame (z.up (e.trans d)) (ht.up d)).advance

theorem legal_sound {x : Word} (l : x.length ≤ n) {w : Valuation}
    (ok : Legal a n (fun i => x[i]?) w) (t : ℕ) (ht : t ≤ a.time.eval n) :
    readTime a n w t = observeCfg a.tm (history a x t) := by
  apply (sameRows.iff (frame_fits _ _ _) (history_fits a l ht)).mp
  induction t with
  | zero => rw [initial_board];exact ok.1
  | succ t ih =>
    have k := (sameRows.iff (frame_fits _ _ _)
      (history_fits a l (Nat.le_of_succ_le ht))).mp (ih (Nat.le_of_succ_le ht))
    rw [running_board,← k]
    exact ok.2 _ ht

theorem legal_complete {x : Word} (l : x.length ≤ n) (w : Valuation) :
    ∃ z, Legal a n (fun i => x[i]?) (joinBits w z) := by
  let d := fun t => observeCfg a.tm (history a x t)
  have e (t : ℕ) (ht : t ≤ a.time.eval n) :
      readTime a n (joinBits w (storeRows d)) t = observeCfg a.tm (history a x t) :=
    frame_store w d t (history_fits a l ht)
  refine ⟨storeRows d,?_,fun t ht => ?_⟩
  · rw [e 0 (Nat.zero_le _),initial_board]
    exact fun _ _ => rfl
  rw [e _ ht,e _ ht.le,running_board]
  exact fun _ _ => rfl

def resultAt (n : ℕ) (w : Valuation) : Stream :=
  output a.tm a.outputAlphabet (readTime a n w (a.time.eval n))

theorem see_result (l : Num Γ u) : See Γ (fun x w => resultAt a (u x) w) := by
  intro B Δ r e i hi
  exact (visible_frame ((capacity_num a l).up e) ((l.poly a.time).up e)).output _ hi

theorem result_of_legal {x : Word} (l : x.length ≤ n) {w : Valuation}
    (ok : Legal a n (fun i => x[i]?) w) (i : ℕ) : resultAt a n w i = (h x)[i]? := by
  rw [resultAt,legal_sound a l ok _ le_rfl]
  exact final_output a l i

end

end Xu.Complexity.Stack
