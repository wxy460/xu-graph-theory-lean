import XuGraph.Chapter04.LabelTables
import Mathlib.Tactic.FinCases

namespace Xu

theorem FlowTable.move {n m : ℕ} (T : FlowTable n m) {f g : Fin m → ℕ} {k : ℕ}
    (p : T.network.Route) (h : T.network.Flow (lift f)) (s : p.Simple)
    (hk : 0 < k) (a : Marking.amount T.limit f p.edges = k)
    (b : ∀ i, Marking.revise T.limit f p.edges i = g i) :
    T.network.Augmenting (lift f) p ∧ T.network.augment (lift f) p = lift g ∧
    T.network.bottleneck (lift f) p = k := by
  have u : ∀ e, (T.limit e : ℝ) = T.network.weight e := fun _ => rfl
  have v : T.network.Flow ((Nat.cast : ℕ → ℝ) ∘ f) := h
  have e : T.network.bottleneck (lift f) p = k :=
    (Marking.amount_cast Marking.nat_arithmetic u v.1 p).symm.trans (congrArg Nat.cast a)
  have i : T.network.Augmenting (lift f) p :=
    ⟨s,fun z m => lt_of_lt_of_le (e.symm ▸ Nat.cast_pos.mpr hk : 0 < T.network.bottleneck (lift f) p)
      (T.network.bottleneck_le _ _ z m)⟩
  have q := Marking.revision_cast Marking.nat_arithmetic u v i
  rw [funext b] at q
  exact ⟨i,q.symm,e⟩

namespace Figure418
open FlowTable
set_option maxHeartbeats 1400000

def T (m : ℕ) : FlowTable 6 10 where
  ends := ![(0,1),(1,2),(2,3),(3,7),(0,4),(4,5),(5,6),(6,7),(2,5),(5,2)]
  limit := fun i => if i < 8 then m else 1
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel

abbrev N (m : ℕ) := (T m).network

def full (i : ℕ) : Fin 10 → ℕ := fun e => if e < 8 then i else 0
def odd (i : ℕ) : Fin 10 → ℕ := fun e =>
  if e < 2 then i+1 else if e < 6 then i else if e < 8 then i+1 else if e = 8 then 1 else 0
def top (m : ℕ) : Fin 10 → ℕ := fun i => if i < 4 then m else 0

def down (m : ℕ) : (N m).Route :=
  .cons (y := 1) (0,false) rfl <| .cons (y := 2) (1,false) rfl <|
  .cons (y := 5) (8,false) rfl <| .cons (y := 6) (6,false) rfl <|
  .cons (7,false) rfl (.nil _)

def up (m : ℕ) : (N m).Route :=
  .cons (y := 4) (4,false) rfl <| .cons (y := 5) (5,false) rfl <|
  .cons (y := 2) (8,true) rfl <| .cons (y := 3) (2,false) rfl <|
  .cons (3,false) rfl (.nil _)

variable {m i : ℕ}

theorem forward_step (h : i < m) (u : (N m).Flow (lift (full i))) :
    (N m).Augmenting (lift (full i)) (down m) ∧
    (N m).augment (lift (full i)) (down m) = lift (odd i) ∧
    (N m).bottleneck (lift (full i)) (down m) = 1 := by
  have a : Marking.amount (T m).limit (full i) (down m).edges = 1 := by
    change min (min (min (min (m-i) (m-i)) 1) (m-i)) (m-i) = 1
    omega
  refine (show (1 : ℝ) = ↑(1 : ℕ) by norm_num) ▸ ?_
  apply (T m).move _ u _ Nat.one_pos a
  · intro e
    rw [Marking.revise,a]
    fin_cases e <;> rfl
  change [0,1,2,5,6,7].Nodup (α := Fin 8)
  decide

theorem reverse_step (h : i < m) (u : (N m).Flow (lift (odd i))) :
    (N m).Augmenting (lift (odd i)) (up m) ∧
    (N m).augment (lift (odd i)) (up m) = lift (full (i+1)) ∧
    (N m).bottleneck (lift (odd i)) (up m) = 1 := by
  have a : Marking.amount (T m).limit (odd i) (up m).edges = 1 := by
    change min (min (min (min (m-i) (m-i)) 1) (m-i)) (m-i) = 1
    omega
  refine (show (1 : ℝ) = ↑(1 : ℕ) by norm_num) ▸ ?_
  apply (T m).move _ u _ Nat.one_pos a
  · intro e
    rw [Marking.revise,a]
    fin_cases e <;> rfl
  change [0,4,5,2,3,7].Nodup (α := Fin 8)
  decide

theorem start : lift (full 0) = 0 := by
  funext e
  have v : full 0 e = 0 := (show ∀ i, full 0 i = 0 by decide) e
  simp [lift,v]

theorem alternating (h : i ≤ m) :
    (N m).Iterates (N m).Augmenting (2*i) 0 (lift (full i)) ∧
    (N m).Flow (lift (full i)) ∧ (N m).value (lift (full i)) = 2 * i := by
  induction i with
  | zero =>
    rw [start,Nat.mul_zero]
    refine ⟨.done _,(N m).zero_flow,?_⟩
    simp [CapacityNetwork.value,CapacityNetwork.net]
  | succ i ih =>
    obtain ⟨it,u,v⟩ := ih (by omega)
    obtain ⟨a,b,c⟩ := forward_step h u
    obtain ⟨r,t⟩ := (N m).augmented u a
    rw [b] at r
    rw [b,c,v] at t
    obtain ⟨d,e,j⟩ := reverse_step h r
    obtain ⟨q,l⟩ := (N m).augmented r d
    rw [e] at q
    rw [e,j,t] at l
    refine ⟨?_,q,by rw [l];push_cast;ring⟩
    rw [Nat.mul_succ]
    apply (N m).iterates_append it
    refine .step (p := down m) a ?_
    rw [b]
    refine .step (p := up m) d ?_
    rw [e]
    exact .done _

theorem max_value (m : ℕ) :
    (N m).Maximum (lift (full m)) ∧ (N m).value (lift (full m)) = 2*m := by
  obtain ⟨_,f,v⟩ := alternating (le_refl m)
  have s : IsSide (n := 6) {0} := by decide
  have c : (N m).capacity ((T m).cut {0} s) = 2*m := by
    rw [FlowTable.cut_cost]
    have w : (T m).crossing {0} = {0,4} := by
      change (T 0).crossing {0} = _
      decide +kernel
    rw [cost,w,Finset.sum_pair (by decide)]
    change ((↑(m+m) : ℝ)) = _
    push_cast
    ring
  exact ⟨((N m).optimal_of_equal _ f _ (v.trans c.symm)).1,v⟩

theorem no_order_bound (b : ℕ → ℕ → ℕ) :
    ∃ m, 0 < m ∧ b (Fintype.card (Fin 8)) (Fintype.card (Fin 10)) < 2*m ∧
      (N m).Iterates (N m).Augmenting (2*m) 0 (lift (full m)) ∧
      (N m).Maximum (lift (full m)) := by
  let j := b (Fintype.card (Fin 8)) (Fintype.card (Fin 10)) + 1
  exact ⟨j,Nat.succ_pos _,by unfold j; omega,(alternating (le_refl j)).1,(max_value j).1⟩

end Figure418
end Xu
