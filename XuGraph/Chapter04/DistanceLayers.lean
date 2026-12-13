import XuGraph.Chapter04.SeparatedSides

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} (D : DGraph V E) [Fintype V] {x y z : V} {r : ℕ}

noncomputable def withinSteps (x : V) (r : ℕ) := univ.filter (fun v => D.distance x v ≤ r)

theorem mem_within {v : V} : v ∈ D.withinSteps x r ↔ D.distance x v ≤ r := by
  simp [withinSteps]

theorem center_mem (x : V) (r : ℕ) : x ∈ D.withinSteps x r :=
  D.mem_within.mpr (by rw [distance,Chain.distance_self];simp)

theorem next_within (h : y ∈ D.withinSteps x r) (a : y = z ∨ D.Arc y z) :
    z ∈ D.withinSteps x (r+1) := by
  have m : D.distance y z ≤ 1 := Chain.distance_one.mpr a
  apply D.mem_within.mpr
  rw [Nat.cast_add,Nat.cast_one]
  exact (Chain.triangle _ x y z).trans (add_le_add (D.mem_within.mp h) m)

theorem layer_size (h : y ∉ D.withinSteps x (r+1)) :
    (D.withinSteps x r).card + D.vertexConnectivity ≤ (D.withinSteps x (r+1)).card := by
  have m : Chain.Gap D.step (D.withinSteps x r) (D.withinSteps x (r+1))ᶜ := by
    refine ⟨⟨_,D.center_mem x r⟩,⟨y,mem_compl.mpr h⟩,disjoint_left.mpr ?_,?_⟩
    · exact fun _ a b => mem_compl.mp b (D.next_within a (.inl rfl))
    exact fun _ a _ b e => mem_compl.mp b (D.next_within a (.inr e))
  have b := m.bound
  rw [card_compl] at b
  unfold vertexConnectivity
  omega

variable [Fintype E] [DecidableEq V]

theorem first_layer (s : D.Simple) (x : V) :
    D.minOut + 1 ≤ (D.withinSteps x 1).card := by
  have m : D.minOut ≤ D.outDegree x := inf'_le _ (mem_univ _)
  rw [D.out_card s] at m
  let S := univ.filter (D.Arc x)
  have t : x ∉ S := fun i => D.arc_distinct s (mem_filter.mp i).2 rfl
  have b : insert x S ⊆ D.withinSteps x 1 := by
    refine insert_subset (D.center_mem _ _) ?_
    exact fun _ i => D.next_within (D.center_mem x 0) (.inr (mem_filter.mp i).2)
  have c := card_le_card b
  rw [card_insert_of_notMem t] at c
  exact (Nat.succ_le_succ m).trans c

theorem final_layer (s : D.Simple) (h : y ∉ D.withinSteps x (r+1)) :
    D.minIn + 1 ≤ ((D.withinSteps x r)ᶜ).card := by
  have m : D.minIn ≤ D.inDegree y := inf'_le _ (mem_univ _)
  rw [D.indegree_count s] at m
  let S := univ.filter (fun z => D.Arc z y)
  have t : y ∉ S := fun i => D.arc_distinct s (mem_filter.mp i).2 rfl
  have b : insert y S ⊆ (D.withinSteps x r)ᶜ := by
    intro z i
    apply mem_compl.mpr
    intro a
    exact h (D.next_within a ((mem_insert.mp i).imp_right (fun u : z ∈ S => (mem_filter.mp u).2)))
  have c := card_le_card b
  rw [card_insert_of_notMem t] at c
  exact (Nat.succ_le_succ m).trans c

theorem cumulative (s : D.Simple) (h : y ∉ D.withinSteps x (r+1)) :
    D.minOut + 1 + D.vertexConnectivity * r ≤ (D.withinSteps x (r+1)).card := by
  induction r with
  | zero => simpa using D.first_layer s x
  | succ r ih =>
    have b : y ∉ D.withinSteps x (r+1) := fun t => h (D.next_within t (.inl rfl))
    rw [Nat.mul_succ,← add_assoc]
    exact (Nat.add_le_add_right (ih b) _).trans (D.layer_size h)

theorem far_pair (s : D.Simple) {m : ℕ} (t : D.distance x y = ↑(m+3 : ℕ)) :
    D.vertexConnectivity * m + D.minOut + D.minIn + 2 ≤ D.order := by
  have b : y ∉ D.withinSteps x (m+1+1) := by
    rw [D.mem_within,t,ENat.coe_le_coe]
    omega
  have a := D.cumulative s (r := m) (x := x) (y := y)
    (fun w => b (D.next_within w (.inl rfl)))
  have c := D.final_layer s b
  have l := card_le_univ (D.withinSteps x (m+1))
  rw [card_compl] at c
  unfold order
  omega

end Xu.DGraph
