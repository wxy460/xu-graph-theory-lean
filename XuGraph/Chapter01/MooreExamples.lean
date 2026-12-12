import XuGraph.Chapter01.CycleDistance

namespace Xu
open Finset
variable {V E : Type*} {d : ℕ}

theorem DGraph.max_of_regular [Fintype V] [Fintype E] [DecidableEq V]
    (D : DGraph V E) (h : D.Regular d) : D.maxDegree = d := by
  haveI := D.vertices
  have first : D.maxOut = d := sup'_eq_of_forall univ_nonempty D.outDegree (fun x _ => (h x).1)
  have second : D.maxIn = d := sup'_eq_of_forall univ_nonempty D.inDegree (fun x _ => (h x).2)
  rw [maxDegree,first,second,max_self]

theorem DGraph.cycle_regular (n : ℕ) : (cycleGraph n).Regular 1 := by
  intro x
  constructor
  · simp only [outDegree,tail,cycleGraph]
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · exact if_pos rfl
    · exact fun _ _ ne => if_neg ne
  · simp only [inDegree,head,cycleGraph,← eq_sub_iff_add_eq]
    rw [sum_ite_eq']
    simp

theorem DGraph.cycle_moore (k : ℕ) : (cycleGraph k).Moore 1 k := by
  refine ⟨⟨(cycleGraph k).max_of_regular (cycle_regular k),(cycle_diameter k).le⟩,?_⟩
  simp [order,directedMoore_one]

theorem complete_directed_moore (d : ℕ) : (completeDigraph d).Moore d 1 := by
  refine ⟨⟨(completeDigraph d).max_of_regular (complete_regular d),?_⟩,?_⟩
  · rw [Nat.cast_one]
    apply Chain.diameter_le.mpr
    exact fun x y => Chain.distance_one.mpr
      (or_iff_not_imp_left.mpr ((complete_digraph d).2 x y))
  · simp [DGraph.order,directedMoore,sum_range_succ,add_comm]

theorem UGraph.cycle_regular (n : ℕ) : (cycleGraph n).Regular 2 := by
  intro x
  change (DGraph.cycleGraph n).underlying.degree x = 2
  rw [DGraph.underlying_degree,DGraph.degree,((DGraph.cycle_regular n) x).1,
    ((DGraph.cycle_regular n) x).2]

theorem UGraph.cycle_moore (k : ℕ) : (cycleGraph (2*k)).Moore 2 k := by
  refine ⟨⟨sup'_eq_of_forall univ_nonempty (cycleGraph (2*k)).degree (fun x _ => cycle_regular (2*k) x),?_⟩,?_⟩
  · rw [cycle_diameter,ENat.coe_le_coe]; omega
  · simp [order,undirectedMoore_two]

theorem UGraph.complete_moore [Fintype V] [Fintype E] [DecidableEq V]
    (G : UGraph V E) (h : G.Complete) : G.Moore (G.order-1) 1 := by
  haveI := G.vertices
  refine ⟨⟨sup'_eq_of_forall univ_nonempty G.degree (fun x _ => G.complete_degree h x),?_⟩,?_⟩
  · rw [Nat.cast_one]
    apply Chain.diameter_le.mpr
    exact fun x y => Chain.distance_one.mpr (or_iff_not_imp_left.mpr (h.2 x y))
  · have pos : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
    simp [undirectedMoore]
    omega

end Xu
