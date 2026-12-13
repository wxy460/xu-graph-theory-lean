import XuGraph.Chapter05.TourOrders

namespace Xu.Salesman.TwoOpt

open Finset
variable {V W : Type*} {l r : List V} {x : V} {d : V → V → W}

def change (l : List V) (i j : ℕ) :=
  l.take i ++ ((l.drop i).take j).reverse ++ (l.drop i).drop j

def candidates (l : List V) :=
  (List.range (l.length+1)).flatMap fun i =>
    (List.range ((l.drop i).length+1)).map (change l i)

theorem candidate_iff : r ∈ candidates l ↔
    ∃ A B C, l = A ++ B ++ C ∧ r = A ++ B.reverse ++ C := by
  rw [candidates,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,t⟩
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    refine ⟨l.take i,(l.drop i).take j,(l.drop i).drop j,?_,rfl⟩
    rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
  rintro ⟨A,B,C,rfl,rfl⟩
  refine ⟨A.length,List.mem_range.mpr (by simp),List.mem_map.mpr ⟨B.length,?_,?_⟩⟩
  · rw [List.mem_range,List.append_assoc,List.drop_left,List.length_append]
    omega
  rw [change,List.append_assoc (as := A) (bs := B),List.take_left,List.drop_left,List.take_left,
    List.drop_left]

theorem perm (m : r ∈ candidates l) : r.Perm l := by
  obtain ⟨A,B,C,rfl,rfl⟩ := candidate_iff.mp m
  exact ((List.reverse_perm B).append_left A).append_right C

variable [AddCommMonoid W] [LinearOrder W]

def Improve (d : V → V → W) (x : V) (l r : List V) :=
  r ∈ candidates l ∧ via d x r x < via d x l x

def Stable (d : V → V → W) (x : V) (l : List V) :=
  ∀ r ∈ candidates l, via d x l x ≤ via d x r x

def nextMove (d : V → V → W) (x : V) (l : List V) :=
  ((candidates l).filter fun r => decide (via d x r x < via d x l x)).argmin fun r =>
    via d x r x

theorem none_iff : nextMove d x l = none ↔ Stable d x l := by
  simp only [nextMove,List.argmin_eq_none,List.filter_eq_nil_iff,decide_eq_true_eq,not_lt,Stable]

theorem improving (h : nextMove d x l = some r) : Improve d x l r := by
  classical
  obtain ⟨u,v⟩ := List.mem_filter.mp (List.argmin_eq_some_iff.mp h).1
  exact ⟨u,of_decide_eq_true v⟩

theorem Improve.visits (h : Improve d x l r) (a : Visits x l) : Visits x r := by
  have p := (perm h.1).cons x
  exact ⟨p.nodup_iff.mpr a.1,fun i => p.mem_iff.mpr (a.2 i)⟩

def trace (d : V → V → W) (x : V) : ℕ → List V → List (List V)
  | 0, l => [l]
  | n+1, l => match nextMove d x l with
    | none => [l]
    | some r => l :: trace d x n r

def run (d : V → V → W) (x : V) (l : List V) := trace d x l.length.factorial l

theorem steps (d : V → V → W) (x : V) (n : ℕ) (l : List V) :
    (trace d x n l).IsChain (Improve d x) := by
  induction n generalizing l with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace]
    cases h : nextMove d x l with
    | none => exact List.IsChain.singleton _
    | some r =>
      have v := ih r
      have b := improving h
      have e : ∃ q, trace d x n r = r :: q := by
        cases n with
        | zero => exact ⟨[],rfl⟩
        | succ n => rw [trace];split <;> exact ⟨_,rfl⟩
      obtain ⟨q,k⟩ := e
      change (l :: trace d x n r).IsChain _
      rw [k] at v ⊢
      exact .cons_cons b v

noncomputable def cheaper [Fintype V] [DecidableEq V] (d : V → V → W) (x : V) (l : List V) :=
  (orders x).filter fun r => via d x r x < via d x l x

theorem decrease [Fintype V] [DecidableEq V] (a : Visits x l) (h : Improve d x l r) :
    (cheaper d x r).card < (cheaper d x l).card := by
  have m := h.visits a
  apply card_lt_card
  refine ⟨fun q u => ?_,fun b => ?_⟩
  · obtain ⟨s,k⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨s,k.trans h.2⟩
  exact lt_irrefl _ (mem_filter.mp (b (mem_filter.mpr ⟨mem_orders.mpr m,h.2⟩))).2

theorem done [Fintype V] [DecidableEq V] {n : ℕ} (a : Visits x l)
    (t : (cheaper d x l).card ≤ n) :
    ∃ s r, trace d x n l = s ++ [r] ∧ Visits x r ∧ Stable d x r ∧
      via d x r x ≤ via d x l x := by
  induction n generalizing l with
  | zero =>
    refine ⟨[],l,rfl,a,none_iff.mp ?_,le_rfl⟩
    cases h : nextMove d x l with
    | none => rfl
    | some r =>
      have b := decrease a (improving h)
      omega
  | succ n ih =>
    rw [trace]
    cases h : nextMove d x l with
    | none => exact ⟨[],l,rfl,a,none_iff.mp h,le_rfl⟩
    | some r =>
      have b := improving h
      have k := decrease a b
      obtain ⟨s,u,e,i,j,q⟩ := ih (b.visits a) (by omega)
      exact ⟨l :: s,u,congrArg (l :: ·) e,i,j,q.trans b.2.le⟩

theorem correct [Fintype V] (d : V → V → W) (a : Visits x l) :
    (run d x l).IsChain (Improve d x) ∧
    ∃ s r, run d x l = s ++ [r] ∧ Visits x r ∧ Stable d x r ∧ via d x r x ≤ via d x l x := by
  classical
  refine ⟨steps _ _ _ _,done a ?_⟩
  have z := card_le_card (show cheaper d x l ⊆ orders x from filter_subset _ _)
  rw [count_orders,← a.length,Nat.add_sub_cancel] at z
  exact z

end Xu.Salesman.TwoOpt
