import XuGraph.Chapter04.LabellingMethod
import XuGraph.Chapter02.ForestSize

namespace Xu
open Finset
variable {V E R : Type*} [Fintype V] [DecidableEq V]

theorem DGraph.outgoing_count (D : DGraph V E) (L : List E) :
    ∑ v, (D.outgoing L v).length = L.length := by
  induction L with
  | nil => simp [outgoing]
  | cons e L ih =>
    have step (v : V) : (D.outgoing (e :: L) v).length =
        (D.outgoing L v).length + if D.tail e = v then 1 else 0 := by
      by_cases h : D.tail e = v <;> simp [outgoing,h]
    simp_rw [step]
    rw [sum_add_distrib,ih]
    simp

namespace Marking

def directions (L : List E) := L.flatMap fun e => [(e,false),(e,true)]

def lists (D : DGraph V E) (L : List E) := D.paired.outgoing (directions L)

omit [Fintype V] in
theorem lists_cover (D : DGraph V E) {L : List E} (l : ∀ e, e ∈ L) :
    LabelQueue.Covers D.paired (lists D L) := by
  apply D.paired.outgoing_covers
  rintro ⟨e,_|_⟩ <;> exact List.mem_flatMap.mpr ⟨e,l e,by simp⟩

theorem lists_count (D : DGraph V E) (L : List E) :
    ∑ v, (lists D L v).length = 2 * L.length := by
  rw [lists,DGraph.outgoing_count]
  induction L with
  | nil => rfl
  | cons e L ih =>
    change (directions L).length + 2 = 2 * (L.length+1)
    omega

variable {D : DGraph V E} {s t : V} {out : V → List (E × Bool)}
  [LinearOrder R] [Zero R] [Add R] [Sub R]

def Checked (D : DGraph V E) (s : V) (c : E → R) (p : Pass V E R) :=
  p.marks.Valid D.paired (positive c p.flow) s

omit [Add R] in
theorem checked_labels (o : LabelQueue.Covers D.paired out)
    (c f : E → R) (t : V) : Checked D s c ⟨f,labels D s t out c f⟩ :=
  (LabelQueue.seek_spec o (positive c f) s t).1

theorem history_checked [DecidableEq E] (o : LabelQueue.Covers D.paired out)
    (s t : V) (c f : E → R) (n : ℕ) :
    let r := run D s t out c n f
    ∀ p ∈ r.last :: r.history, Checked D s c p := by
  induction n generalizing f with
  | zero =>
    dsimp only [run]
    intro p m
    obtain rfl := List.mem_singleton.mp m
    exact LabelQueue.initial_valid _ _ _
  | succ n ih =>
    rw [run]
    dsimp only
    split
    · intro p m
      rcases List.mem_cons.mp m with rfl|a
      · exact ih _ _ List.mem_cons_self
      rcases List.mem_cons.mp a with rfl|b
      · exact checked_labels o _ _ _
      exact ih _ _ (List.mem_cons_of_mem _ b)
    intro p m
    obtain rfl := List.mem_singleton.mp m
    exact checked_labels o _ _ _

variable [Fintype E]

def passCost (out : V → List (E × Bool)) (t : V) (Q : LabelQueue V (E × Bool)) :=
  Fintype.card V + Q.entries.length + Q.scanned.length +
    (∑ v ∈ Q.scanned.toFinset, (out v).length) +
    (if t ∈ Q.entries then 2 * Q.level t else 0) + Fintype.card E

omit [LinearOrder R] [Zero R] [Add R] [Sub R] in
theorem pass_bound {Q : LabelQueue V (E × Bool)} {ok : E × Bool → Bool}
    (h : Q.Valid D.paired ok s) (c : ∑ v, (out v).length = 2 * Fintype.card E) (t : V) :
    passCost out t Q ≤ 5 * Fintype.card V + 3 * Fintype.card E := by
  have scan : ∑ v ∈ Q.scanned.toFinset, (out v).length ≤ 2 * Fintype.card E :=
    le_trans (sum_le_sum_of_subset (subset_univ _)) c.le
  have a := h.unique.length_le_card
  have b : Q.scanned.length ≤ Q.entries.length := by
    rw [LabelQueue.entries,List.length_append];omega
  unfold passCost
  split
  · rename_i i
    have l := h.level_lt i
    omega
  omega

def tableCost (out : V → List (E × Bool)) (t : V) (r : Result V E R) :=
  2 * Fintype.card E * Fintype.card V +
    ((r.last :: r.history).map (fun p => passCost out t p.marks)).sum

omit [LinearOrder R] [Zero R] [Add R] [Sub R] [DecidableEq V] in
theorem network_size (N : CapacityNetwork V E) :
    2 ≤ Fintype.card V ∧ Fintype.card V ≤ 2 * Fintype.card E := by
  letI : Nontrivial V := ⟨N.source,N.sink,N.distinct⟩
  have a := Fintype.one_lt_card (α := V)
  have l := N.graph.underlying.component_lower
  rw [N.graph.underlying.connected_iff_one.mp (N.graph.connected_underlying.mp N.connected),
    UGraph.order,UGraph.size] at l
  exact ⟨a,by omega⟩

theorem cost_bound [DecidableEq E] (N : CapacityNetwork V E) {φ : R → ℝ}
    (a : Arithmetic φ) {c f : E → R} (u : ∀ e, φ (c e) = N.weight e)
    (h : N.Flow (φ ∘ f)) {L : List E} (l : ∀ e, e ∈ L) (d : L.Nodup) :
    let out := lists N.graph L
    let r := solve N.graph N.source N.sink out c f
    tableCost out N.sink r ≤ 15 * Fintype.card V * Fintype.card E ^ 2 := by
  intro out r
  let n := Fintype.card V
  let m := Fintype.card E
  have cover := lists_cover N.graph l
  have eq : L.length = m := by
    rw [← List.toFinset_card_of_nodup d,show L.toFinset = univ by ext;simp [l],card_univ]
  have q : ∑ v, (out v).length = 2*m := (lists_count _ _).trans (by rw [eq])
  have b : 2*r.history.length ≤ n*m := (solve_correct N φ a u cover h).2
  have v : ∀ p ∈ r.last :: r.history, Checked N.graph N.source c p :=
    history_checked cover _ _ _ _ _
  obtain ⟨i,j⟩ := network_size N
  have p : 2 ≤ n*m := by
    have x : 1 ≤ m := by unfold m;omega
    exact le_trans i (Nat.le_mul_of_pos_right _ x)
  have z : r.history.length + 1 ≤ n*m := by omega
  let S := r.last :: r.history
  have y : (S.map (fun w => passCost out N.sink w.marks)).sum ≤ S.length * (13*m) := by
    have aux (T : List (Pass V E R)) (valid : ∀ w ∈ T, Checked N.graph N.source c w) :
        (T.map (fun w => passCost out N.sink w.marks)).sum ≤ T.length * (13*m) := by
      induction T with
      | nil => simp
      | cons w T ih =>
        have cut := pass_bound (valid w List.mem_cons_self) q N.sink
        have rest := ih fun u k => valid u (List.mem_cons_of_mem _ k)
        rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
        unfold m at *
        omega
    exact aux S v
  have mm : 1 ≤ m := by unfold m;omega
  have pre : 2*m*n ≤ 2*m*n*m := Nat.le_mul_of_pos_right _ mm
  refine (Nat.add_le_add pre (y.trans (Nat.mul_le_mul_right (13*m) z))).trans ?_
  unfold m n
  exact le_of_eq (by ring)

end Marking
end Xu
