import XuGraph.Chapter04.LevelLane

namespace Xu.Tiling.LevelSearch.Quick
open Packed

variable {i j n c : ℕ} {t : List Arc} {keep : Bands → Bool}

theorem read_mask (p : 0 < i) (l : List ℕ) :
    slot (l.foldr (fun j a => if j == 0 then a else (65535*pos n j 0) ||| a) 0) (center n i) =
      if i ∈ l then 65535 else 0 := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons]
    by_cases q : j = 0
    · rw [if_pos (beq_iff_eq.mpr q),ih]
      simp [q,p.ne']
    rw [if_neg (mt beq_iff_eq.mp q),slot_or,ih]
    have w : (2*n+1)*j+n = center n i ↔ j = i := by
      rw [center,Nat.add_right_cancel_iff,Nat.mul_right_inj (by omega)]
    rw [Nat.mul_comm 65535, pos, Nat.sub_zero, single (by decide),if_congr w rfl rfl]
    by_cases u : j = i
    · subst j
      by_cases v : i ∈ l <;> simp [v]
    · simp [u,Ne.symm u]

theorem center_mask (p : 0 < i) (q : i < n) (z : ℕ) :
    slot (z &&& mask n) (center n i) = slot z (center n i) := by
  rw [mask,slot_and,read_mask p,if_pos (List.mem_range.mpr q)]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 16) (slot_lt _ _)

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

theorem read_multiply (l : t.length ≤ 15) (p : Bool) (n c i : ℕ) :
    slot ((t.map (flow p n)).sum*clean n c) i =
      (t.map fun e => slot (flow p n e*clean n c) i).sum := by
  have z : (t.map (flow p n)).sum*clean n c = (t.map fun e => flow p n e*clean n c).sum := by
    clear l
    induction t with
    | nil => simp
    | cons e t ih => simp [Nat.add_mul,ih]
  rw [z]
  exact (read_sum (k := 4094) t _ (by omega) (fun e _ j => flow_le p n e c j) i).1

theorem same_balance (h : bounded n t) (l : t.length ≤ 15)
    (a : ((make n t).adj*clean n c) &&& mask n = ((make n t).diag*clean n c) &&& mask n)
    (p : 0 < i) (q : i < n) : (t.map (balance (values n (clean n c)) i)).sum = 0 := by
  have x := congrArg (fun z => slot z (center n i)) a
  dsimp only [make] at x
  rw [center_mask p q,center_mask p q,read_multiply l,read_multiply l] at x
  have y := congrArg (fun u : ℕ => (u : ℤ)) x
  dsimp only at y
  clear a x l
  suffices ((t.map fun e => slot (flow true n e*clean n c) (center n i)).sum : ℤ) -
      ((t.map fun e => slot (flow false n e*clean n c) (center n i)).sum : ℤ)
        = (t.map (balance (values n (clean n c)) i)).sum by
    rw [← this,show _ = _ from y,sub_self]
  clear y
  induction t with
  | nil => simp
  | cons e t ih =>
    specialize ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    have w := flow_balance e (h e (by simp)) i c
    simp only [List.map_cons,List.sum_cons,Nat.cast_add]
    omega

theorem correct (h : bounded n t) (l : t.length ≤ 15) (a : valid keep n (make n t) c) :
    verified keep n t (values n (clean n c)) := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at a
  obtain ⟨⟨⟨u,v⟩,w⟩,f⟩ := a
  simp only [verified, Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,List.mem_range,get_value _ (Nat.zero_le n),get_value _ (le_refl n)]
  refine ⟨⟨⟨by exact_mod_cast u,by omega⟩,?_⟩,?_⟩
  · intro i hi
    by_cases e : i = 0
    · exact .inl e
    · exact .inr (same_balance h l w (by omega) hi)
  · rcases f with (⟨lo,hi⟩|r)|r
    · left; left
      rw [Bool.not_eq_true',Bool.eq_false_iff]
      intro inc
      have z := of_decide_eq_true (List.all_eq_true.mp inc _ (List.mem_range.mpr lo))
      rw [get_value _ lo.le,get_value _ lo] at z
      exact (not_lt_of_ge hi) (by exact_mod_cast z)
    · exact .inl (.inr r)
    · exact .inr r

end Xu.Tiling.LevelSearch.Quick
