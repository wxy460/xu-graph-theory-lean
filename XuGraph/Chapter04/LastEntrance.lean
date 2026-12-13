import XuGraph.Chapter02.ArborescenceCount
import XuGraph.Chapter01.EulerCriteria

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {x r : V} {T : Finset E}

def LastEntrance (T : Finset E) : List E → Prop
  | [] => True
  | e :: l => e ∉ l ∧ (e ∈ T → ∀ a, D.head a = D.head e → a ∉ T → a ∈ l) ∧
      LastEntrance T l

def AllIn (l : List E) (v : V) := ∀ a, D.head a = v → a ∈ l

def AllOut (l : List E) (v : V) := ∀ a, D.tail a = v → a ∈ l

theorem entrance_nodup {l : List E} (h : D.LastEntrance T l) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons e l ih => exact List.nodup_cons.mpr ⟨h.1,ih h.2.2⟩

theorem entrance_precedence {l : List E} (h : D.LastEntrance T l)
    {a : E} (t : a ∈ T) (m : a ∈ l) (i : E) (hi : D.head i = D.head a) (n : i ∉ T) :
    i ∈ l := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    rcases List.mem_cons.mp m with rfl | ma
    · exact List.mem_cons_of_mem _ (h.2.1 t _ hi n)
    exact List.mem_cons_of_mem _ (ih h.2.2 ma)

variable [DecidableEq V] [Fintype E]

theorem stopped_initial (b : D.Balanced) (p : D.DirectedWalk x r)
    (t : p.Trail) (st : D.AllIn p.edges x) : x = r := by
  by_contra ne
  have eq := D.trail_balance p x
  have s := t.sum_eq (fun e => if D.head e = x then 1 else 0)
    fun e m => if_neg fun a => m (st e a)
  have le := t.sum_le (fun e => if D.tail e = x then 1 else 0)
  rw [if_pos rfl,if_neg (Ne.symm ne),s,add_zero] at eq
  exact (Nat.not_succ_le_self (D.inDegree x)) (eq.symm.trans_le (le.trans_eq (b x)))

theorem exhausted (b : D.Balanced) (p : D.DirectedWalk r r) (t : p.Trail)
    (v : V) (st : D.AllIn p.edges v) : D.AllOut p.edges v := by
  classical
  intro a ha
  by_contra miss
  have eq := Nat.add_right_cancel (D.trail_balance p v)
  have s := t.sum_eq (fun e => if D.head e = v then 1 else 0)
    fun e m => if_neg fun h => m (st e h)
  let w := fun e => if D.tail e = v then 1 else 0
  have lt : p.edgeSum w < ∑ e, w e := by
    rw [Chain.edgeSum,← List.sum_toFinset w t]
    apply lt_of_lt_of_le _ (sum_le_sum_of_subset (subset_univ (insert a p.edges.toFinset)))
    rw [sum_insert (by simpa using miss)]
    exact Nat.lt_add_of_pos_left (by simp [w,ha])
  exact (lt.ne (eq.trans (s.trans (b v).symm)))

variable [Fintype V]

omit [Fintype E] in
theorem tree_entry {l : List E} (tree : D.SpanningOutTree r T) (h : D.LastEntrance T l)
    {a : E} (t : a ∈ T) (m : a ∈ l) : D.AllIn l (D.head a) := by
  intro i hi
  by_cases it : i ∈ T
  · obtain ⟨_,z,c⟩ := ((D.onEdges T).out_tree_degrees r).mp tree
    have n : D.head a ≠ r := fun e => (Nat.ne_of_gt
      (((D.onEdges T).in_positive_iff r).mpr ⟨⟨a,t⟩,e⟩)) z
    have he := ((D.one_incoming T _).mp (c _ n)).unique ⟨it,hi⟩ ⟨t,rfl⟩
    exact he.symm ▸ m
  exact D.entrance_precedence h t m i hi it

theorem edmonds_johnson_circuit (b : D.Balanced) (tree : D.SpanningOutTree r T)
    (p : D.DirectedWalk x r) (h : D.LastEntrance T p.edges) (st : D.AllIn p.edges x) :
    p.EulerCircuit := by
  have t : p.Trail := D.entrance_nodup h
  obtain rfl := D.stopped_initial b p t st
  have all (v : V) : D.AllOut p.edges v ∧ v ∈ p.vertices := by
    have reach := tree.2 v
    induction reach with
    | refl => exact ⟨D.exhausted b p t _ st,p.start_mem⟩
    | @tail y z _ step ih =>
      obtain ⟨a,ha⟩ := step
      have e : D.ends a = (y,z) := ha
      have m := ih.1 a (congrArg Prod.fst e)
      have al : D.AllIn p.edges z := (show D.head a = z from congrArg Prod.snd e) ▸
        D.tree_entry tree h a.property m
      exact ⟨D.exhausted b p t _ al,p.vertex_of_edge D.compatible m
        (by rw [D.compatible e];simp)⟩
  exact ⟨rfl,t,fun a => (all _).1 a rfl,fun v => (all v).2⟩

end Xu.DGraph
