import XuGraph.Chapter02.Computation.Routines
import XuGraph.Chapter02.Computation.Machine

namespace Xu.Complexity.Stack

open Function Polynomial

def Small {A : Type} (size val : A → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, val x ≤ p.eval (size x)

structure Context (A : Type) where
  size : A → ℕ
  Key : Type
  read : Key → A → Word
  small : ∀ k, Small size (fun x => (read k x).length)

variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}

def Reads (Γ : Context A) (addr : Γ.Key → ℕ) (x : A) (s : Store) :=
  ∀ i, s (addr i) = Γ.read i x

theorem Reads.put_above {d : Γ.Key → ℕ} {x : A} (h : Reads Γ d x s)
    (hk : ∀ i, d i < k) (w : Word) : Reads Γ d x (put s k w) := by
  intro i
  rw [off_put (hk i).ne,h i]

def Calc (Γ : Context A) (f : A → Word) : Prop :=
  ∃ p : Polynomial ℕ, (∀ x, (f x).length ≤ p.eval (Γ.size x)) ∧
    ∀ m (d : Γ.Key → ℕ), (∀ i, d i < m) → ∃ a : Code, ∀ (x : A) (s : Store),
      Reads Γ d x s → Clean s m → Runs a s (put s m (f x)) (p.eval (Γ.size x))

theorem Calc.bound (h : Calc Γ f) : Small Γ.size (fun x => (f x).length) := by
  obtain ⟨p,t,_⟩ := h
  exact ⟨p,t⟩

theorem Calc.eq (h : Calc Γ f) (e : ∀ x, f x = g x) : Calc Γ g :=
  funext e ▸ h

theorem Calc.pull (h : Calc Γ f) (r : B → A)
    (e : ∀ y, Δ.size y = Γ.size (r y)) (addr : Γ.Key → Δ.Key)
    (val : ∀ i y, Δ.read (addr i) y = Γ.read i (r y)) :
    Calc Δ (fun y => f (r y)) := by
  obtain ⟨p,t,c⟩ := h
  refine ⟨p,fun y => by rw [e];exact t (r y),fun m d hm => ?_⟩
  obtain ⟨a,ha⟩ := c m (d ∘ addr) (fun i => hm _)
  refine ⟨a,fun y s hs hk => ?_⟩
  rw [e]
  exact ha (r y) s (fun i => (hs (addr i)).trans (val i y)) hk

theorem Calc.read (Γ : Context A) (i : Γ.Key) : Calc Γ (Γ.read i) := by
  obtain ⟨p,t⟩ := Γ.small i
  refine ⟨9*p+2,fun x => ?_,fun m d hm => ?_⟩
  · simp only [eval_add,eval_mul,eval_ofNat]
    have hx : (Γ.read i x).length ≤ p.eval (Γ.size x) := t x
    omega
  refine ⟨copy (d i) m (m+1),fun x s hs hk => ?_⟩
  have r := copy_run (hm i).ne (Nat.ne_of_lt (Nat.lt_succ_of_lt (hm i)))
    (Nat.lt_succ_self m).ne (hk (Nat.le_succ _))
  rw [hs i,hk (le_refl m),List.append_nil] at r
  simp only [eval_add,eval_mul,eval_ofNat]
  exact r.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (t x)) _)

def original : Context Word where
  size := List.length
  Key := Unit
  read _ x := x
  small _ := ⟨X,fun _ => by simp⟩

theorem Calc.machine {f : Word → Word} (h : Calc original f) : PolyTime f := by
  obtain ⟨p,_,c⟩ := h
  obtain ⟨a,h⟩ := c 1 (fun _ => 0) (fun _ => Nat.zero_lt_succ 0)
  apply polynomial (.seq a (clear 0)) (p + (2*X+1))
  intro x
  have k : Clean (single 0 x) 1 := by
    intro j e
    exact off_put (show j ≠ 0 by omega) (fun _ => []) _
  have q := h x (single 0 x) (fun _ => at_put _ _ _) k
  have r := q.seq (clear_run x (i := 0) ((off_put (by decide : 0 ≠ 1) _ _).trans (at_put _ _ _)))
  have hx : put (single 0 x) 0 [] = (fun _ => []) := by
    rw [single,put_put]
    exact put_self (fun _ => []) _
  rw [put_swap (by decide : 1 ≠ 0),hx] at r
  simp only [eval_add,eval_mul,eval_ofNat,eval_one,eval_X]
  exact r

theorem input : Calc original id := Calc.read original ()

theorem Calc.nil : Calc Γ (fun _ => []) := by
  refine ⟨1,fun x => by simp,fun m _ _ => ⟨.skip,fun x s _ k => ?_⟩⟩
  rw [k.put_nil le_rfl,eval_one]
  exact Runs.skip

theorem Calc.cons (h : Calc Γ f) (b : Bool) : Calc Γ (fun x => b :: f x) := by
  obtain ⟨p,t,c⟩ := h
  refine ⟨p+1,fun x => ?_,fun m d hm => ?_⟩
  · simpa using Nat.succ_le_succ (t x)
  obtain ⟨a,ha⟩ := c m d hm
  refine ⟨.seq a (.push m b),fun x s hs hk => ?_⟩
  have r := (ha x s hs hk).seq (Runs.push (i := m) (v := b))
  rwa [at_put,put_put,← eval_one (x := Γ.size x),← eval_add] at r

theorem Calc.const (w : Word) : Calc Γ (fun _ => w) := by
  induction w with
  | nil => exact Calc.nil
  | cons b _ ih => exact ih.cons b

theorem Calc.tail (h : Calc Γ f) : Calc Γ (fun x => (f x).tail) := by
  obtain ⟨p,t,c⟩ := h
  refine ⟨p+1,fun x => ?_,fun m d hm => ?_⟩
  · simp only [List.length_tail,eval_add,eval_one]
    have := t x
    omega
  obtain ⟨a,ha⟩ := c m d hm
  refine ⟨.seq a (.pop m),fun x s hs hk => ?_⟩
  have r := (ha x s hs hk).seq (Runs.pop (i := m))
  rw [at_put,put_put] at r
  rwa [eval_add,eval_one]

end Xu.Complexity.Stack
