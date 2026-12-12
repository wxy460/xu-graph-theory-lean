import XuGraph.Chapter01.OddCycleCounts

namespace Xu.DGraph
open Finset

def doubleDigon : DGraph Bool (Bool × Bool) := ⟨inferInstance,fun i => (i.1,!i.1)⟩

theorem doubleDigon_euler : doubleDigon.Eulerian := by
  apply doubleDigon.euler_iff.mpr
  constructor
  · intro x y
    cases x <;> cases y
    · exact .refl
    · exact .single (.inl ⟨(false,false),rfl⟩)
    · exact .single (.inl ⟨(true,false),rfl⟩)
    exact .refl
  unfold Balanced BalancedAt
  decide +kernel

theorem doubleDigon_pairs (i j k : Bool) :
    Chain.CycleEdges doubleDigon.step {(i,j),(!i,k)} := by
  let p : doubleDigon.DirectedWalk i i :=
    .cons (i,j) rfl (.cons (!i,k) (by simp [doubleDigon]) (.nil _))
  refine ⟨i,p,⟨Nat.succ_pos _,?_,?_⟩,?_⟩
  · cases i <;> simp [p,Chain.vertices]
  · cases i <;> simp [Chain.Trail,p,Chain.edges]
  intro e
  simp [p,Chain.edges]

theorem doubleDigon_count (i j : Bool) :
    #(Chain.cyclesThrough doubleDigon.step (i,j)) = 2 := by
  have classify : ∀ (a b : Bool) (S : Finset (Bool × Bool)), (a,b) ∈ S → #S ≤ 2 →
      (∑ e ∈ S, if doubleDigon.tail e = false then 1 else 0 : ℕ) =
      (∑ e ∈ S, if doubleDigon.head e = false then 1 else 0) →
      S = {(a,b),(!a,false)} ∨ S = {(a,b),(!a,true)} := by decide +kernel
  have eq : Chain.cyclesThrough doubleDigon.step (i,j) =
      {({(i,j),(!i,false)} : Finset (Bool × Bool)),{(i,j),(!i,true)}} := by
    ext S
    rw [Chain.through_mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨c,m⟩
      refine classify i j S m ?_ (doubleDigon.cycle_equal c false)
      obtain ⟨x,p,h,all⟩ := c
      have same : S = p.edges.toFinset := by ext e;rw [List.mem_toFinset,all]
      rw [same,List.toFinset_card_of_nodup h.2.2]
      have le := (Chain.CycleLength.bound (R := doubleDigon.step) (k := p.length) ⟨x,p,h,rfl⟩).2
      exact le.trans_eq Fintype.card_bool
    rintro (rfl|rfl)
    · exact ⟨doubleDigon_pairs _ _ _,mem_insert_self _ _⟩
    exact ⟨doubleDigon_pairs _ _ _,mem_insert_self _ _⟩
  rw [eq,card_pair]
  intro same
  have m : (!i,false) ∈ ({(i,j),(!i,true)} : Finset (Bool × Bool)) :=
    same ▸ mem_insert_of_mem (mem_singleton_self _)
  cases i <;> simp at m

theorem odd_cycle_converse_fails :
    doubleDigon.Eulerian ∧ ¬ ∀ e, Odd #(Chain.cyclesThrough doubleDigon.step e) := by
  refine ⟨doubleDigon_euler,?_⟩
  intro h
  have n := h (true,true)
  rw [doubleDigon_count,Nat.odd_iff] at n
  omega

end Xu.DGraph
