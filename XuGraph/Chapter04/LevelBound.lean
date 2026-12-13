import XuGraph.Chapter04.TileBalance
import XuGraph.Chapter01.Degrees

namespace Xu.Tiling.Squared.Wiring
open Finset
variable {E V : Type*} [Fintype E] {R : Squared E} (L : R.Wiring V) [DecidableEq V]

omit [DecidableEq V] in
theorem y_le (v : V) : 0 ≤ L.y v ∧ L.y v ≤ R.height := by
  obtain ⟨⟨_|e,_|_⟩,rfl⟩ := L.onto v
  · rw [L.ordinate];exact ⟨le_rfl,R.tiling.tall.le⟩
  · rw [L.ordinate];exact ⟨R.tiling.tall.le,le_rfl⟩
  · obtain ⟨p,_,_,a,b⟩ := R.tiling.fits e (mem_univ _)
    rw [L.ordinate];exact ⟨a,(lt_add_of_pos_right _ p).le.trans b⟩
  obtain ⟨p,_,_,a,b⟩ := R.tiling.fits e (mem_univ _)
  rw [L.ordinate];exact ⟨a.trans (lt_add_of_pos_right _ p).le,b⟩

theorem pos_in {v} (a : v ≠ L.source) : 0 < L.graph.inDegree v := by
  rw [DGraph.inDegree,← card_filter]
  obtain ⟨i,j⟩ := L.incoming a
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j⟩⟩

theorem pos_out {v} (a : v ≠ L.sink) : 0 < L.graph.outDegree v := by
  rw [DGraph.outDegree,← card_filter]
  obtain ⟨i,j⟩ := L.outgoing a
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,j⟩⟩

theorem branching (p : R.Perfect) {v} (a : v ≠ L.source) (b : v ≠ L.sink) :
    3 ≤ L.graph.degree v := by
  classical
  have s := L.pos_in a
  have t := L.pos_out b
  by_contra! f
  unfold DGraph.degree at f
  have i : L.graph.inDegree v = 1 := by omega
  have o : L.graph.outDegree v = 1 := by omega
  rw [DGraph.inDegree,← card_filter] at i
  rw [DGraph.outDegree,← card_filter] at o
  obtain ⟨u,hi⟩ := card_eq_one.mp i
  obtain ⟨w,ho⟩ := card_eq_one.mp o
  have k := L.internal a b
  rw [DGraph.divergence,sum_sub_distrib,← sum_filter,← sum_filter,hi,ho,
    sum_singleton,sum_singleton,sub_eq_zero] at k
  have eq := p k
  subst w
  have m : L.graph.head u = v := (mem_filter.mp (show u ∈ univ.filter (fun i => L.graph.head i = v) by rw [hi]; simp)).2
  have n : L.graph.tail u = v := (mem_filter.mp (show u ∈ univ.filter (fun i => L.graph.tail i = v) by rw [ho]; simp)).2
  exact (L.increasing u).ne (congrArg _ (n.trans m.symm))

variable [Fintype V]

include L in
theorem vertex_bound (p : R.Perfect) : 3 * Fintype.card V ≤ 2 * R.order + 4 := by
  have e (v : V) : 3 ≤ L.graph.degree v +
      ((if L.source = v then 2 else 0) + (if L.sink = v then 2 else 0)) := by
    by_cases a : v = L.source
    · subst v
      rw [if_pos rfl,DGraph.degree]
      have := L.pos_out L.distinct
      omega
    by_cases b : v = L.sink
    · subst v
      rw [if_pos rfl,DGraph.degree]
      have := L.pos_in L.distinct.symm
      omega
    exact (L.branching p a b).trans (Nat.le_add_right _ _)
  have u := sum_le_sum (s := univ) (fun v _ => e v)
  simpa [sum_add_distrib,L.graph.sum_degree,DGraph.size,order,mul_comm] using u

end Xu.Tiling.Squared.Wiring
