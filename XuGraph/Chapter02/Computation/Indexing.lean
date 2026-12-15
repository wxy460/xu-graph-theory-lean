import XuGraph.Chapter02.Computation.Words

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}

structure Lift (Γ : Context A) (Δ : Context B) (r : B → A) where
  size : ∀ y, Δ.size y = Γ.size (r y)
  addr : Γ.Key → Δ.Key
  read : ∀ i y, Δ.read (addr i) y = Γ.read i (r y)

theorem Calc.up (h : Calc Γ f) (l : Lift Γ Δ r) : Calc Δ (fun y => f (r y)) :=
  h.pull r l.size l.addr l.read

theorem Num.up (h : Num Γ u) (l : Lift Γ Δ r) : Num Δ (fun y => u (r y)) :=
  Calc.up (f := fun x => unary (u x)) h l

def Lift.trans {D : Type} {Λ : Context D} {s : D → B}
    (l : Lift Γ Δ r) (e : Lift Δ Λ s) : Lift Γ Λ (fun z => r (s z)) where
  size z := (e.size z).trans (l.size _)
  addr := e.addr ∘ l.addr
  read i z := (e.read _ z).trans (l.read i _)

def trim (i j : ℕ) : Code := .loop j (.seq (.pop i) (.pop j))

theorem trim_run (ij : i ≠ j) (x : Word) (n : ℕ) (h : s j = []) :
    Runs (trim i j) (put (put s i x) j (unary n)) (put s i (x.drop n)) (3*n+1) := by
  induction n generalizing x with
  | zero =>
    have e := put_self (put s i x) j
    rw [off_put ij.symm,h] at e
    rw [show unary 0 = [] from rfl,e,List.drop_zero]
    exact Runs.done ((off_put ij.symm _ _).trans h)
  | succ n ih =>
    have a := (Runs.pop (s := put (put s i x) j (unary (n+1))) (i := i)).seq
      (Runs.pop (i := j))
    rw [off_put ij.symm,at_put,off_put ij,at_put,put_swap ij.symm,put_put,put_put,
        unary_succ,List.tail_cons] at a
    rw [unary_succ,show x.drop (n+1) = x.tail.drop n by
      cases x <;> simp]
    exact (Runs.more (i := j) (by simp) a (ih x.tail)).weaken (by omega)

theorem Calc.drop (h : Calc Γ f) (l : Num Γ u) :
    Calc Γ (fun x => (f x).drop (u x)) := by
  obtain ⟨p,t,c⟩ := h
  obtain ⟨q,z,d⟩ := l
  simp only [unary_length] at z
  refine ⟨p+q+(3*q+1),fun x => ?_,fun m a hm => ?_⟩
  · simp only [List.length_drop,eval_add,eval_one]
    have := t x
    omega
  obtain ⟨b,hb⟩ := c m a hm
  obtain ⟨e,he⟩ := d (m+1) a (fun i => Nat.lt_succ_of_lt (hm i))
  refine ⟨.seq (.seq b e) (trim m (m+1)),fun x s hs hk => ?_⟩
  have r := (hb x s hs hk).seq (he x _ (hs.put_above hm (f x)) (hk.push _))
  simp only [eval_add,eval_mul,eval_one,eval_ofNat]
  exact (r.seq (trim_run (Nat.lt_succ_self m).ne _ _ (hk (Nat.le_succ m)))).weaken
    (by have := z x;omega)

theorem Num.sub (hu : Num Γ u) (hv : Num Γ v) : Num Γ (fun x => u x - v x) := by
  apply (Calc.drop hu hv).eq
  intro x
  simp [unary,List.drop_replicate]

def Pair (u : A → ℕ) := {x : A × ℕ // x.2 < u x.1}

def inner (h : Num Γ u) : Context (Pair u) where
  size y := Γ.size y.val.1
  Key := Option Γ.Key
  read
    | none, y => unary y.val.2
    | some i, y => Γ.read i y.val.1
  small := by
    rintro (_|i)
    · obtain ⟨p,t⟩ := h.bound
      exact ⟨p,fun y => (unary_length y.val.2).le.trans (y.property.le.trans (t _))⟩
    · obtain ⟨p,t⟩ := Γ.small i
      exact ⟨p,fun y => t y.val.1⟩

def inside (h : Num Γ u) : Lift Γ (inner h) (fun y => y.val.1) where
  size _ := rfl
  addr := some
  read _ _ := rfl

theorem index (h : Num Γ u) : Num (inner h) (fun y => y.val.2) :=
  Calc.read (inner h) none

end Xu.Complexity.Stack
