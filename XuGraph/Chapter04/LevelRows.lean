import XuGraph.Chapter04.LevelWide

namespace Xu.Tiling.LevelSearch.Reduced.Wide


variable {i j n c : ℕ} {t : List Arc} {keep : Bands → Bool}

theorem read_mask (i n : ℕ) (l : List ℕ) :
    slot (l.foldr (fun j a => (4194303*pos n j 0) ||| a) 0) (center n i) =
      if i ∈ l then 4194303 else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons,slot_or,ih]
    have w : (2*n+1)*j+n = center n i ↔ j = i := by
      rw [center,Nat.add_right_cancel_iff,Nat.mul_right_inj (by omega)]
    rw [Nat.mul_comm 4194303,pos,Nat.sub_zero,single (by decide),if_congr w rfl rfl]
    by_cases u : j = i
    · subst j
      by_cases v : i ∈ l <;> simp [v]
    · simp [u,Ne.symm u]

theorem center_mask (p : 2 ≤ i) (q : i ≤ n) (z : ℕ) :
    slot (z &&& mask n) (center n i) = slot z (center n i) := by
  have w : i ∈ List.range' 2 (n-1) := List.mem_range'.mpr ⟨i-2,by omega,by omega⟩
  rw [mask,slot_and,read_mask,if_pos w]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 22) (slot_lt _ _)

theorem get_value (c : ℕ) (p : i ≤ n) :
    height (values n c) i = (fastSlot c i : ℤ) := by
  rw [height,values,List.getElem?_map,List.getElem?_eq_getElem (by simp;omega)]
  simp

def bounded (n : ℕ) (t : List Arc) := ∀ e ∈ t, e.1 ≤ n ∧ e.2 ≤ n

theorem flow_balance (e : Arc) (h : e.1 ≤ n ∧ e.2 ≤ n) (i c : ℕ) :
    (slot (flow true n e*clean n c) (center n i) : ℤ) -
      (slot (flow false n e*clean n c) (center n i) : ℤ) =
      balance (values n (clean n c)) i e := by
  simp only [flow,Bool.false_eq_true,↓reduceIte,read_pair,
    read_pos _ _ h.2,read_pos _ _ h.1,balance,difference,
    get_value _ h.1,get_value _ h.2,fastSlot_eq,Nat.cast_add]
  by_cases s : e.1 = i <;> by_cases t : e.2 = i <;> simp [s,t]

theorem read_multiply (l : t.length ≤ 31) (p : Bool) (n c i : ℕ) :
    slot ((t.map (flow p n)).sum*clean n c) i =
      (t.map fun e => slot (flow p n e*clean n c) i).sum := by
  have z : (t.map (flow p n)).sum*clean n c = (t.map fun e => flow p n e*clean n c).sum := by
    clear l
    induction t with
    | nil => simp
    | cons e t ih => simp [Nat.add_mul,ih]
  rw [z]
  exact (read_sum (k := 131070) t _ (by omega) (fun e _ j => flow_le p n e c j) i).1


def product (n : ℕ) (t : List Arc) (p : Bool) (v : ℕ) :=
  (t.map (flow p n)).sum * v

theorem net (h : bounded n t) (l : t.length ≤ 31) (i c : ℕ) :
    (t.map (balance (values n (clean n c)) i)).sum =
      (fastSlot (product n t true (clean n c)) (center n i) : ℤ) -
        fastSlot (product n t false (clean n c)) (center n i) := by
  rw [fastSlot_eq,fastSlot_eq,product,product,read_multiply l,read_multiply l]
  clear l
  induction t with
  | nil => simp
  | cons e t ih =>
    specialize ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have w := flow_balance e (h e (by simp)) i c
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    omega

def balanced (n : ℕ) (t : List Arc) (v : ℕ) :=
  (product n t true v &&& mask n) == (product n t false v &&& mask n)

theorem zero (h : bounded n t) (l : t.length ≤ 31)
    (a : balanced n t (clean n c)) (p : 2 ≤ i) (q : i ≤ n) :
    (t.map (balance (values n (clean n c)) i)).sum = 0 := by
  have x := congrArg (fun z => slot z (center n i)) (beq_iff_eq.mp a)
  dsimp only at x
  rw [center_mask p q,center_mask p q] at x
  rw [net h l,fastSlot_eq,fastSlot_eq,x,sub_self]

end Xu.Tiling.LevelSearch.Reduced.Wide
