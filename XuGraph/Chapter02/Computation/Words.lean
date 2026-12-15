import XuGraph.Chapter02.Computation.Context

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}

theorem Calc.append (h : Calc Γ f) (l : Calc Γ g) : Calc Γ (fun x => f x ++ g x) := by
  obtain ⟨p,t,c⟩ := h
  obtain ⟨q,u,e⟩ := l
  refine ⟨q+p+(8*p+2),fun x => ?_,fun m d hm => ?_⟩
  · simp only [List.length_append,eval_add,eval_mul,eval_ofNat]
    have := t x
    have := u x
    omega
  obtain ⟨a,ha⟩ := e m d hm
  obtain ⟨b,hb⟩ := c (m+1) d (fun i => Nat.lt_succ_of_lt (hm i))
  refine ⟨.seq (.seq a b) (move (m+1) m (m+2)),fun x s hs hk => ?_⟩
  have r := (ha x s hs hk).seq (hb x _ (hs.put_above hm (g x)) (hk.push _))
  have z := move_run (Nat.succ_ne_self m) (Nat.lt_succ_self _).ne
    (show m ≠ m+2 by omega) ((hk.push (g x) |>.push (f x)) le_rfl)
  rw [at_put,off_put (Nat.lt_succ_self m).ne,at_put,put_put,
    (hk.push (g x)).put_nil le_rfl,put_put] at z
  simp only [eval_add,eval_mul,eval_ofNat]
  exact (r.seq z).weaken (by have := t x; omega)

theorem Calc.backmap (h : Calc Γ f) (b : Bool → Bool) :
    Calc Γ (fun x => ((f x).map b).reverse) := by
  obtain ⟨p,t,c⟩ := h
  refine ⟨p+(4*p+1),fun x => ?_,fun m d hm => ?_⟩
  · simp only [List.length_reverse,List.length_map,eval_add]
    exact (t x).trans (Nat.le_add_right _ _)
  obtain ⟨a,ha⟩ := c (m+1) d (fun i => Nat.lt_succ_of_lt (hm i))
  refine ⟨.seq a (pour (m+1) m b),fun x s hs hk => ?_⟩
  have z := pour_run b (Nat.succ_ne_self m) (f x) (at_put s (m+1) _)
  rw [off_put (Nat.lt_succ_self m).ne,hk (le_refl m),List.append_nil,
    put_put,hk.put_nil (Nat.le_succ m)] at z
  simp only [eval_add,eval_mul,eval_ofNat,eval_one]
  exact ((ha x s hs (hk.later (Nat.le_succ m))).seq z).weaken (by have := t x; omega)

theorem Calc.reverse (h : Calc Γ f) : Calc Γ (fun x => (f x).reverse) :=
  (h.backmap id).eq (by simp)

theorem Calc.map (h : Calc Γ f) (b : Bool → Bool) : Calc Γ (fun x => (f x).map b) :=
  (h.backmap b).reverse.eq (by simp)

theorem Calc.select {test : A → Word} (h : Calc Γ test) (cond : Option Bool → Bool)
    (l : Calc Γ f) (r : Calc Γ g) :
    Calc Γ (fun x => if cond (test x).head? then f x else g x) := by
  obtain ⟨p,t,c⟩ := h
  obtain ⟨q,u,e⟩ := l
  obtain ⟨w,v,d⟩ := r
  refine ⟨p+((2*p+1)+(q+w)+1),fun x => ?_,fun m j hm => ?_⟩
  · simp only [eval_add,eval_mul,eval_one,eval_ofNat]
    have := u x
    have := v x
    split <;> omega
  obtain ⟨a,ha⟩ := c m j hm
  obtain ⟨b,hb⟩ := e m j hm
  obtain ⟨z,hz⟩ := d m j hm
  refine ⟨.seq a (.test m cond (.seq (clear m) b) (.seq (clear m) z)),fun x s hs hk => ?_⟩
  have ht := ha x s hs hk
  have he := erase_run (hk (le_refl m)) (test x)
  have := t x
  simp only [eval_add,eval_mul,eval_ofNat,eval_one]
  split
  · next h =>
    exact (ht.seq (Runs.yes (by rw [at_put];exact h) (he.seq (hb x s hs hk)))).weaken (by omega)
  · next h =>
    exact (ht.seq (Runs.no (by rw [at_put];simpa using h) (he.seq (hz x s hs hk)))).weaken (by omega)

def unary (n : ℕ) : Word := List.replicate n true

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

theorem unary_succ (n : ℕ) : unary (n+1) = true :: unary n := List.replicate_succ

theorem unary_add (n m : ℕ) : unary (n+m) = unary n ++ unary m := List.replicate_add ..

def Num (Γ : Context A) (u : A → ℕ) := Calc Γ (fun x => unary (u x))

variable {u v : A → ℕ}

theorem Num.const (k : ℕ) : Num Γ (fun _ => k) := Calc.const _

theorem Num.eq (h : Num Γ u) (e : ∀ x, u x = v x) : Num Γ v := funext e ▸ h

theorem Num.bound (h : Num Γ u) : Small Γ.size u := by
  simpa using Calc.bound h

theorem Num.add (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => u x + v x) :=
  (Calc.append hu hv).eq fun _ => (unary_add ..).symm

theorem Num.succ (h : Num Γ u) : Num Γ (fun x => u x + 1) := h.add (.const 1)

theorem Calc.length (h : Calc Γ f) : Num Γ (fun x => (f x).length) := by
  apply (h.map (fun _ => true)).eq
  intro x
  simp [unary]

end Xu.Complexity.Stack
