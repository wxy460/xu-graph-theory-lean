import XuGraph.Chapter07.AtomBounds

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype V]

omit [Fintype V] in
theorem block_lt (s : D.Simple) (i : x ∈ A) : D.outBlock A x < A.card := by
  refine card_lt_card ⟨filter_subset _ _,fun h => ?_⟩
  exact D.arc_distinct s (mem_filter.mp (h i)).2 rfl

variable [Fintype E] [DecidableEq V]

theorem PositiveLAtom.formula (a : D.PositiveLAtom A) (s : D.Simple) (t : D.VertexTransitive)
    (i : x ∈ A) :
    let r := D.outBlock A x
    r < A.card ∧ r < D.minDegree ∧ D.edgeConnectivity = (D.minDegree-r)*A.card ∧
    D.minDegree ≤ D.minDegree + r * (D.minDegree-r-1) ∧
    D.minDegree + r * (D.minDegree-r-1) = (D.minDegree-r)*(r+1) ∧
    (D.minDegree-r)*(r+1) ≤ D.edgeConnectivity := by
  have b := a.partition s t
  have j := block_lt s i
  have e := part_smaller s b a a.1.1 i
  have l := (part_cut s b a i).1
  rw [a.1.2.2,mul_comm] at l
  refine ⟨j,e,l,Nat.le_add_right _ _,?_,l.symm ▸ Nat.mul_le_mul_left _ j⟩
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (D.outBlock A x)]
  have u := Nat.mul_le_mul_right (D.outBlock A x) (show 1 ≤ D.minDegree - D.outBlock A x by omega)
  rw [one_mul] at u
  omega

theorem PositiveLAtom.maximal (a : D.PositiveLAtom A) (s : D.Simple) (t : D.VertexTransitive) :
    D.edgeConnectivity = D.minDegree := by
  obtain ⟨x,i⟩ := coe_nonempty.mp a.1.2.1.1
  obtain ⟨_,_,_,l,h,u⟩ := a.formula s t i
  exact le_antisymm D.edge_minDegree (l.trans (h.le.trans u))

theorem reverse_min_degree (D : DGraph V E) : D.reverse.minDegree = D.minDegree := by
  unfold minDegree minOut minIn
  rw [show D.reverse.outDegree = D.inDegree from funext fun x => (D.reverse_degrees x).1,
    show D.reverse.inDegree = D.outDegree from funext fun x => (D.reverse_degrees x).2]
  rw [min_comm]

theorem PositiveLAtom.single_maximal (a : D.PositiveLAtom A) (s : D.Simple) (k : A.card = 1) :
    D.edgeConnectivity = D.minDegree := by
  obtain ⟨v,rfl⟩ := card_eq_one.mp k
  have e := D.strong_iff_cut.mp a.1.1 ↑({v} : Finset V) a.1.2.1.1 a.1.2.1.2
  obtain ⟨f,i,j⟩ := e
  have g : ∀ u ∈ (↑({v} : Finset V) : Set V), ∃ w ∉ (↑({v} : Finset V) : Set V), D.Arc u w := by
    intro u m
    exact ⟨_,j,f,Prod.ext ((mem_singleton.mp i).trans (mem_singleton.mp m).symm) rfl⟩
  refine le_antisymm D.edge_minDegree ?_
  rw [← a.1.2.2]
  exact (D.min_lesser v).trans ((min_le_left _ _).trans
    (D.exits_bound s (mem_singleton_self v) g))

theorem edge_transitive_lambda (s : D.Simple) (c : D.Strong) (t : D.EdgeTransitive) :
    D.edgeConnectivity = D.minDegree := by
  cases subsingleton_or_nontrivial V with
  | inl _ => exact (edge_maximum s c t).2
  | inr _ =>
    obtain ⟨A,a⟩ := has_latom c
    have k := a.edge_singleton s t
    rcases latom_sign.mp a with p|p
    · exact p.single_maximal s k
    rw [← reverse_edge,← reverse_min_degree]
    exact (reverse_latom.mpr p).single_maximal (D.reverse_simple s) k

end DGraph

end
end Xu
