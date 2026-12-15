import XuGraph.Chapter02.Computation.Language

namespace Xu.Complexity.Stack

open Function
variable {s t u : Store} {i j k n m : ℕ} {a b : Code} {v : Bool} {q : Option Bool → Bool}

def clear (i : ℕ) : Code := .loop i (.pop i)

theorem clear_run (x : Word) (h : s i = x) :
    Runs (clear i) s (put s i []) (2*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have e := put_self s i
    rw [h] at e
    rw [e]
    exact .done h
  | cons a x ih =>
    have step := Runs.pop (s := s) (i := i)
    rw [h,List.tail_cons] at step
    have r := Runs.more (i := i) (by rw [h]; simp) step (ih (at_put s i x))
    rw [put_put] at r
    exact r.weaken (by simp;omega)

def writeHead (i j : ℕ) (f : Bool → Bool) : Code :=
  .test i (fun b => b.getD false) (.push j (f true)) (.push j (f false))

theorem write_head_run {a : Bool} {x : Word} (h : s i = a :: x) (f : Bool → Bool) (j : ℕ) :
    Runs (writeHead i j f) s (put s j (f a :: s j)) 2 := by
  cases a
  · exact Runs.no (by rw [h];rfl) Runs.push
  exact Runs.yes (by rw [h];rfl) Runs.push

def pour (i j : ℕ) (f : Bool → Bool := id) : Code :=
  .loop i (.seq (writeHead i j f) (.pop i))

theorem pour_run (f : Bool → Bool) (ij : i ≠ j) (x : Word) (h : s i = x) :
    Runs (pour i j f) s (put (put s i []) j ((x.map f).reverse ++ s j)) (4*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have e := put_self s i
    rw [h] at e
    simp only [e,List.map_nil,List.reverse_nil,List.nil_append,put_self]
    exact Runs.done h
  | cons a x ih =>
    have r := (write_head_run h f j).seq (Runs.pop (i := i))
    rw [off_put ij, h, List.tail_cons] at r
    have t := ih (at_put (put s j (f a :: s j)) i x)
    rw [put_put,off_put (Ne.symm ij),at_put,put_swap (Ne.symm ij) _ _ [],put_put] at t
    have w := Runs.more (i := i) (by rw [h];simp) r t
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact w.weaken (by simp;omega)

def doubleHead (i j k : ℕ) : Code :=
  .test i (fun b => b.getD false)
    (.seq (.push j true) (.push k true)) (.seq (.push j false) (.push k false))

theorem double_run {a : Bool} {x : Word} (h : s i = a :: x) (jk : j ≠ k) :
    Runs (doubleHead i j k) s (put (put s j (a :: s j)) k (a :: s k)) 3 := by
  have r := (Runs.push (s := s) (i := j) (v := a)).seq (Runs.push (i := k) (v := a))
  rw [off_put jk.symm] at r
  cases a
  · exact Runs.no (by rw [h];rfl) r
  exact Runs.yes (by rw [h];rfl) r

def fan (i j k : ℕ) : Code := .loop i (.seq (doubleHead i j k) (.pop i))

theorem fan_run (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (x : Word) (h : s i = x) :
    Runs (fan i j k) s (put (put (put s i []) j (x.reverse ++ s j)) k (x.reverse ++ s k))
      (5*x.length+1) := by
  induction x generalizing s with
  | nil =>
    have e := put_self s i
    rw [h] at e
    simp only [e,List.reverse_nil,List.nil_append,put_self]
    exact Runs.done h
  | cons a x ih =>
    have r := (double_run h jk).seq (Runs.pop (i := i))
    rw [off_put ik,off_put ij,h,List.tail_cons] at r
    have t := ih (at_put (put (put s j (a :: s j)) k (a :: s k)) i x)
    rw [put_put,off_put ij.symm,off_put jk,at_put,off_put ik.symm,at_put,
      put_swap ik.symm _ _ [],put_swap ij.symm _ _ [],put_swap jk.symm,put_put,put_put] at t
    have w := Runs.more (i := i) (by rw [h];simp) r t
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact w.weaken (by simp;omega)

def copy (i j k : ℕ) : Code := .seq (pour i k) (fan k i j)

theorem copy_run (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hk : s k = []) :
    Runs (copy i j k) s (put s j (s i ++ s j)) (9*(s i).length+2) := by
  have l := pour_run id ik (s i) (s := s) rfl
  rw [hk,List.append_nil,List.map_id] at l
  have b := fan_run ik.symm jk.symm ij (s i).reverse (at_put (put s i []) k _)
  rw [off_put ik,at_put,off_put jk,off_put ij.symm,put_put] at b
  have he : put (put s i []) k [] = put s i [] := by
    have e := put_self s k
    rw [hk] at e
    rw [put_swap ik,e]
  rw [he,List.reverse_reverse,List.append_nil,put_put,put_self,List.length_reverse] at b
  exact (l.seq b).weaken (by omega)

def move (i j k : ℕ) : Code := .seq (pour i k) (pour k j)

theorem move_run (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (hk : s k = []) :
    Runs (move i j k) s (put (put s i []) j (s i ++ s j)) (8*(s i).length+2) := by
  have l := pour_run id ik (s i) (s := s) rfl
  rw [hk,List.append_nil,List.map_id] at l
  have b := pour_run id jk.symm (s i).reverse (at_put (put s i []) k _)
  rw [off_put jk,off_put ij.symm,put_put] at b
  have he : put (put s i []) k [] = put s i [] := by
    have e := put_self s k
    rw [hk] at e
    rw [put_swap ik,e]
  rw [he,List.map_id,List.reverse_reverse,List.length_reverse] at b
  exact (l.seq b).weaken (by omega)

theorem erase_run (e : s i = []) (x : Word) : Runs (clear i) (put s i x) s (2*x.length+1) := by
  have r := clear_run x (at_put s i x)
  have h := put_self s i
  rw [e] at h
  rwa [put_put,h] at r

def Clean (s : Store) (k : ℕ) := ∀ ⦃j⦄, k ≤ j → s j = []

theorem Clean.later (h : Clean s k) (ij : k ≤ j) : Clean s j :=
  fun _ e => h (ij.trans e)

theorem Clean.push (h : Clean s k) (w : Word) : Clean (put s k w) (k+1) := by
  intro j hj
  rw [off_put (by omega : j ≠ k),h (by omega)]

theorem Clean.put_nil (h : Clean s k) (ij : k ≤ j) : put s j [] = s := by
  simpa only [h ij] using put_self s j

end Xu.Complexity.Stack
