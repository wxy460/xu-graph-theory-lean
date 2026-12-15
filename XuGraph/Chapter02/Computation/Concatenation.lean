import XuGraph.Chapter02.Computation.Indexing

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}

def buffer (s : Store) (m : ℕ) (w : Word) (j : ℕ) :=
  put (put s m w) (m+1) (unary j)

theorem buffer_clean (h : Clean s m) (w : Word) (j : ℕ) :
    Clean (buffer s m w j) (m+2) := (h.push w).push _

def gather (m : ℕ) (a : Code) :=
  Code.loop (m+1) (.seq (.pop (m+1)) (.seq a (move (m+2) m (m+3))))

variable {a : Code} {w z : Word} {cost : ℕ}

theorem gather_one (c : Clean s m)
    (h : Runs a (buffer s m w j) (put (buffer s m w j) (m+2) z) cost)
    (hz : z.length ≤ cost) :
    Runs (.seq (.pop (m+1)) (.seq a (move (m+2) m (m+3))))
      (buffer s m w (j+1)) (buffer s m (z ++ w) j) (9*cost+3) := by
  have start : Runs (.pop (m+1)) (buffer s m w (j+1)) (buffer s m w j) 1 := by
    have t := Runs.pop (s := buffer s m w (j+1)) (i := m+1)
    unfold buffer at *
    rw [at_put,unary_succ,List.tail_cons,put_put] at t
    exact t
  have k := buffer_clean c w j
  have t := move_run (by omega : m+2 ≠ m) (by omega : m+2 ≠ m+3)
    (by omega : m ≠ m+3) (k.push z le_rfl)
  rw [at_put,off_put (by omega : m ≠ m+2),put_put,k.put_nil le_rfl] at t
  unfold buffer at t
  rw [off_put (by omega : m ≠ m+1),at_put,put_swap (Nat.succ_ne_self m),put_put] at t
  exact (start.seq (h.seq t)).weaken (by omega)

theorem gather_loop {F : ℕ → Word} (c : Clean s m)
    (h : ∀ j < n, ∀ w, Runs a (buffer s m w j) (put (buffer s m w j) (m+2) (F j)) cost)
    (ht : ∀ j < n, (F j).length ≤ cost) (w : Word) :
    Runs (gather m a) (buffer s m w n) (put s m (((List.range n).flatMap F) ++ w))
      (n * (9*cost+4)+1) := by
  induction n generalizing w with
  | zero =>
    have e := (c.push w).put_nil le_rfl
    simp only [buffer,show unary 0 = [] from rfl,e,List.range_zero,List.flatMap_nil,
      List.nil_append,zero_mul,zero_add]
    exact Runs.done (c.push w le_rfl)
  | succ n ih =>
    have first := gather_one c (h n (Nat.lt_succ_self _) w) (ht n (Nat.lt_succ_self _))
    have next := ih (fun j e => h j (Nat.lt_succ_of_lt e))
      (fun j e => ht j (Nat.lt_succ_of_lt e)) (F n ++ w)
    have z := Runs.more (i := m+1) (by simp [buffer,unary_succ]) first next
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.append_assoc,Nat.succ_mul]
    exact z.weaken (by omega)

theorem flat_bound {F : ℕ → Word} (h : ∀ j < n, (F j).length ≤ cost) :
    ((List.range n).flatMap F).length ≤ n*cost := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun j e => h j (Nat.lt_succ_of_lt e))) (h n (Nat.lt_succ_self _))

theorem Num.collect {F : A → ℕ → Word} (l : Num Γ u)
    (h : Calc (inner l) (fun y => F y.val.1 y.val.2)) :
    Calc Γ (fun x => (List.range (u x)).flatMap (F x)) := by
  obtain ⟨p,z,c⟩ := l
  obtain ⟨q,t,d⟩ := h
  simp only [unary_length] at z
  have bound : ∀ x j, j < u x → (F x j).length ≤ q.eval (Γ.size x) :=
    fun x j hx => t ⟨(x,j),hx⟩
  refine ⟨p+(p*(9*q+4)+1),fun x => ?_,fun m addr hm => ?_⟩
  · simp only [eval_add,eval_mul,eval_ofNat,eval_one]
    exact (flat_bound (bound x)).trans
      ((Nat.mul_le_mul (z x) (by omega : q.eval (Γ.size x) ≤ 9*q.eval (Γ.size x)+4)).trans
        (by omega))
  obtain ⟨b,hb⟩ := c (m+1) addr (fun i => Nat.lt_succ_of_lt (hm i))
  let e : Option Γ.Key → ℕ := fun j => Option.elim j (m+1) addr
  have he : ∀ i, e i < m+2 := by
    rintro (_|i)
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (Nat.lt_succ_of_lt (hm i))
  obtain ⟨a,ha⟩ := d (m+2) e he
  refine ⟨.seq b (gather m a),fun x s hs hk => ?_⟩
  have run : ∀ j < u x, ∀ w, Runs a (buffer s m w j) (put (buffer s m w j) (m+2) (F x j))
      (q.eval (Γ.size x)) := by
    intro j hj w
    refine ha ⟨(x,j),hj⟩ _ ?_ (buffer_clean hk w j)
    rintro (_|i)
    · exact at_put _ _ _
    · change buffer s m w j (addr i) = Γ.read i x
      unfold buffer
      rw [off_put (Nat.lt_succ_of_lt (hm i)).ne,off_put (hm i).ne,hs i]
  have g := gather_loop hk run (bound x) []
  rw [buffer,hk.put_nil le_rfl,List.append_nil] at g
  simp only [eval_add,eval_mul,eval_ofNat,eval_one]
  exact ((hb x s hs (hk.later (Nat.le_succ m))).seq g).weaken
    (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (z x)) 1) _)

theorem Num.flatMap {F : A → ℕ → Word} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Calc Δ (fun y => F (r y) (j y))) :
    Calc Γ (fun x => (List.range (u x)).flatMap (F x)) :=
  l.collect (h (inside l) (index l) fun y => y.property)

end Xu.Complexity.Stack
