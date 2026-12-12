import XuGraph.Chapter01.CycleSets
import XuGraph.Chapter01.AlmostBalanced

namespace Xu
open Finset
variable {V E : Type*} {x y : V} {e : E} {S : Finset E}

namespace UGraph
variable (G : UGraph V E)

def onEdges (S : Finset E) : UGraph V S := ⟨G.vertices,fun i => G.ends i.val⟩

theorem restore_edges (p : (G.onEdges S).Walk x y) :
    ∃ q : G.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges.map Subtype.val := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons a h p ih =>
    obtain ⟨q,v,w⟩ := ih
    exact ⟨.cons a.val h q,congrArg (List.cons _) v,congrArg (List.cons _) w⟩

variable [DecidableEq E] [DecidableEq V]

theorem cycle_in_even (ev : G.EvenOn S) (m : e ∈ S) :
    ∃ C ⊆ S, e ∈ C ∧ Chain.CycleEdges G.step C := by
  let H := G.onEdges S
  have even : H.EvenGraph := by
    intro v
    have eq : G.degreeOn S v = H.degree v :=
      sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl) (fun a => multiplicity v (G.ends a))
    exact eq ▸ ev v
  obtain ⟨a⟩ := G.vertices
  obtain ⟨v,p,hp,me,_⟩ := H.remaining_cycle (e := ⟨e,m⟩) even (.nil a) .nil (by simp [Chain.edges])
  obtain ⟨q,verts,edges⟩ := G.restore_edges p
  refine ⟨q.edges.toFinset,?_,?_,v,q,?_,fun _ => List.mem_toFinset⟩
  · intro f mf
    rw [List.mem_toFinset,edges,List.mem_map] at mf
    obtain ⟨i,_,rfl⟩ := mf
    exact i.property
  · rw [List.mem_toFinset,edges]
    exact List.mem_map.mpr ⟨_,me,rfl⟩
  refine ⟨?_,?_,?_⟩
  · rw [Chain.length,edges,List.length_map];exact hp.1
  · rw [verts];exact hp.2.1
  rw [Chain.Trail,edges]
  exact List.Nodup.map Subtype.val_injective hp.2.2

theorem minimal_cycle_iff :
    BinaryFamily.MinimalAt G.EvenOn e S ↔ Chain.CycleEdges G.step S ∧ e ∈ S := by
  refine ⟨fun h => ?_,fun h => G.cycle_minimal h.1 h.2⟩
  obtain ⟨C,sub,m,c⟩ := G.cycle_in_even h.1 h.2.1
  exact ⟨(h.2.2 _ sub (G.cycle_degree c).1 m) ▸ c,h.2.1⟩

theorem odd_cycle_count [Fintype E] (ev : G.EvenGraph) (e : E) :
    Odd #(Chain.cyclesThrough G.step e) := by
  have same : Chain.cyclesThrough G.step e = BinaryFamily.atoms G.EvenOn e univ := by
    ext C
    rw [Chain.through_mem,BinaryFamily.atom_mem,G.minimal_cycle_iff,and_iff_right (subset_univ _)]
  rw [same]
  exact BinaryFamily.odd_atoms G.evenOn_closed ev (mem_univ _)

end UGraph

variable [Fintype E] [DecidableEq E] [DecidableEq V]

omit [DecidableEq V] in
theorem Chain.cycle_sum_parity {R : E → V → V → Prop}
    (odd : ∀ e, Odd #(cyclesThrough R e)) (f : E → ℕ) :
    Even (∑ C ∈ cycleSets R, ∑ i ∈ C, f i) ↔ Even (∑ i, f i) := by
  have eq : (∑ C ∈ cycleSets R, ∑ i ∈ C, f i) = ∑ i, #(cyclesThrough R i) * f i := by
    have row (C : Finset E) : (∑ i ∈ C, f i) = ∑ i, if i ∈ C then f i else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp_rw [row]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    rfl
  rw [eq,even_sum_iff_even_card_odd,even_sum_iff_even_card_odd]
  simp only [Nat.odd_mul,odd,true_and]

theorem UGraph.euler_iff_odd_cycles (G : UGraph V E) (c : G.Connected) :
    G.Eulerian ↔ ∀ e, Odd #(Chain.cyclesThrough G.step e) := by
  refine ⟨fun h => G.odd_cycle_count (G.euler_iff.mp h).2,?_⟩
  intro odd
  apply G.euler_iff.mpr
  refine ⟨c,?_⟩
  intro v
  apply (Chain.cycle_sum_parity odd (fun i => multiplicity v (G.ends i))).mp
  exact even_sum _ fun C m => (G.cycle_degree (Chain.cycle_sets_mem.mp m)).1 v

namespace DGraph

omit [Fintype E] in
theorem cycle_equal (D : DGraph V E) (c : Chain.CycleEdges D.step S) (v : V) :
    (∑ e ∈ S, if D.tail e = v then 1 else 0 : ℕ) =
    ∑ e ∈ S, if D.head e = v then 1 else 0 := by
  obtain ⟨x,p,h,m⟩ := c
  rw [Chain.CycleEdges.sum h.2.2 m,Chain.CycleEdges.sum h.2.2 m]
  exact Nat.add_right_cancel (D.trail_balance p v)

theorem euler_of_odd_cycles [Fintype V] (D : DGraph V E) (c : D.Connected) (bal : D.AlmostBalanced)
    (odd : ∀ e, Odd #(Chain.cyclesThrough D.step e)) : D.Eulerian := by
  refine D.euler_iff.mpr ⟨c,?_⟩
  intro x
  have par : Even (D.outDegree x) ↔ Even (D.inDegree x) := by
    rw [outDegree,inDegree,← Chain.cycle_sum_parity odd,← Chain.cycle_sum_parity odd
      (fun i => if D.head i = x then 1 else 0)]
    rw [sum_congr rfl fun C m => D.cycle_equal (Chain.cycle_sets_mem.mp m) x]
  have near := bal x
  rw [Nat.even_iff,Nat.even_iff] at par
  unfold BalancedAt
  omega

end DGraph
end Xu
