import XuGraph.Chapter02.Complexity

namespace Xu.Complexity.Stack

open Function

abbrev Store := ℕ → Word

def put (s : Store) (i : ℕ) (w : Word) : Store := update s i w

@[simp] theorem at_put (s : Store) (i : ℕ) (w : Word) : put s i w i = w :=
  update_self _ _ _

@[simp] theorem off_put {i j : ℕ} (h : j ≠ i) (s : Store) (w : Word) : put s i w j = s j :=
  update_of_ne h _ _

@[simp] theorem put_self (s : Store) (i : ℕ) : put s i (s i) = s :=
  update_eq_self _ _

@[simp] theorem put_put (s : Store) (i : ℕ) (w v : Word) :
    put (put s i w) i v = put s i v :=
  update_idem _ _ _

theorem put_swap {i j : ℕ} (h : i ≠ j) (s : Store) (w v : Word) :
    put (put s i w) j v = put (put s j v) i w :=
  update_comm (β := fun _ : ℕ => Word) h w v s

inductive Code where
  | skip
  | push (i : ℕ) (v : Bool)
  | pop (i : ℕ)
  | seq (a b : Code)
  | test (i : ℕ) (q : Option Bool → Bool) (a b : Code)
  | loop (i : ℕ) (a : Code)

inductive Eval : Code → Store → Store → ℕ → Prop where
  | skip (s : Store) : Eval .skip s s 1
  | push (s : Store) (i : ℕ) (v : Bool) : Eval (.push i v) s (put s i (v :: s i)) 1
  | pop (s : Store) (i : ℕ) : Eval (.pop i) s (put s i (s i).tail) 1
  | seq {a b s t u n m} : Eval a s t n → Eval b t u m → Eval (.seq a b) s u (n + m)
  | yes {i q a b s t n} : q (s i).head? = true → Eval a s t n → Eval (.test i q a b) s t (n+1)
  | no {i q a b s t n} : q (s i).head? = false → Eval b s t n → Eval (.test i q a b) s t (n+1)
  | done {i s a} : s i = [] → Eval (.loop i a) s s 1
  | more {i a s t u n m} : s i ≠ [] → Eval a s t n → Eval (.loop i a) t u m →
      Eval (.loop i a) s u (n + m + 1)

def Runs (a : Code) (s t : Store) (n : ℕ) : Prop := ∃ k ≤ n, Eval a s t k

variable {s t u : Store} {i j k n m : ℕ} {a b : Code} {v : Bool} {q : Option Bool → Bool}

theorem Runs.weaken (r : Runs a s t n) (h : n ≤ m) : Runs a s t m := by
  obtain ⟨k,hk,r⟩ := r
  exact ⟨k,hk.trans h,r⟩

theorem Runs.seq (r : Runs a s t n) (l : Runs b t u m) : Runs (.seq a b) s u (n+m) := by
  obtain ⟨k,hk,r⟩ := r
  obtain ⟨j,hj,l⟩ := l
  exact ⟨_,Nat.add_le_add hk hj,.seq r l⟩

theorem Runs.yes (h : q (s i).head? = true) (r : Runs a s t n) : Runs (.test i q a b) s t (n+1) := by
  obtain ⟨k,hk,r⟩ := r
  exact ⟨_,Nat.succ_le_succ hk,.yes h r⟩

theorem Runs.no (h : q (s i).head? = false) (r : Runs b s t n) : Runs (.test i q a b) s t (n+1) := by
  obtain ⟨k,hk,r⟩ := r
  exact ⟨_,Nat.succ_le_succ hk,.no h r⟩

theorem Runs.done (h : s i = []) : Runs (.loop i a) s s 1 := ⟨1,le_rfl,.done h⟩

theorem Runs.more (h : s i ≠ []) (r : Runs a s t n) (l : Runs (.loop i a) t u m) :
    Runs (.loop i a) s u (n+m+1) := by
  obtain ⟨k,hk,r⟩ := r
  obtain ⟨j,hj,l⟩ := l
  exact ⟨_,Nat.succ_le_succ (Nat.add_le_add hk hj),.more h r l⟩

theorem Runs.skip : Runs .skip s s 1 := ⟨1,le_rfl,.skip s⟩

theorem Runs.push : Runs (.push i v) s (put s i (v :: s i)) 1 := ⟨1,le_rfl,.push s i v⟩

theorem Runs.pop : Runs (.pop i) s (put s i (s i).tail) 1 := ⟨1,le_rfl,.pop s i⟩

end Xu.Complexity.Stack
