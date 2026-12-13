import XuGraph.Chapter05.BalanceClasses
import XuGraph.Chapter01.WalkExamples

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {F : Fin k → Set E}

def Equitable [Fintype E] (G : UGraph V E) (F : Fin k → Set E) :=
  G.MatchingPartition F ∧ ∀ i,
    G.size / k ≤ (F i).ncard ∧ (F i).ncard ≤ (G.size+k-1)/k

theorem MatchingPartition.interval [Fintype E] (h : G.MatchingPartition F)
    (b : ∀ i j, (F j).ncard ≤ (F i).ncard + 1) : G.Equitable F := by
  refine ⟨h,fun i => ?_⟩
  have p : 0 < k := (Nat.zero_le i.val).trans_lt i.isLt
  have u : (∑ v, (F v).ncard) < ∑ _v : Fin k, ((F i).ncard + 1) :=
    Finset.sum_lt_sum (fun v _ => b i v) ⟨i,Finset.mem_univ _,Nat.lt_succ_self _⟩
  have d : (∑ _v : Fin k, (F i).ncard) < ∑ v, ((F v).ncard + 1) :=
    Finset.sum_lt_sum (fun v _ => b v i) ⟨i,Finset.mem_univ _,Nat.lt_succ_self _⟩
  rw [h.total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at u
  rw [Finset.sum_add_distrib,h.total,Finset.sum_const,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul,smul_eq_mul,mul_one,mul_comm] at d
  exact ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).mpr u),
    (Nat.le_div_iff_mul_le p).mpr (by omega)⟩

theorem MatchingPartition.necessary [Fintype E] (h : G.MatchingPartition F)
    (n : ∀ i, (F i).Nonempty) : k ≤ G.size := by
  have t := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin k))
    (fun i => (F i).ncard) 1 (fun i _ => (ncard_pos (Set.toFinite _)).mpr (n i))
  simpa [h.total] using t

theorem Equitable.nonempty [Fintype E] (h : G.Equitable F) (l : G.Loopless)
    (k' : k ≤ G.size) (i : Fin k) : G.Matching (F i) := by
  have p : 0 < k := (Nat.zero_le i.val).trans_lt i.isLt
  have a : 1 ≤ G.size / k := (Nat.le_div_iff_mul_le p).mpr (by simpa)
  exact (h.1.1 i).matching l ((ncard_pos (Set.toFinite _)).mp (a.trans (h.2 i).1))

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem Loopless.max_le_size (l : G.Loopless) : G.maxDegree ≤ G.size := by
  refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ fun x _ => ?_
  classical
  rw [degree]
  simp only [G.mult_inc l,← Finset.card_filter]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem Sides.equitable (B : G.Sides) (a : G.maxDegree ≤ k) :
    ∃ F : Fin k → Set E, G.Equitable F := by
  obtain ⟨_,t⟩ := B.partition a
  obtain ⟨F,u,b⟩ := t.minimize B.no_loops
  exact ⟨_,u.interval b⟩

theorem Sides.equitable_iff (B : G.Sides) (a : G.maxDegree ≤ k) :
    (∃ F : Fin k → Set E, G.Equitable F ∧ ∀ i, G.Matching (F i)) ↔ k ≤ G.size := by
  refine ⟨fun ⟨_,t,w⟩ => t.1.necessary (fun i => (w i).2.1),fun d => ?_⟩
  obtain ⟨F,h⟩ := B.equitable a
  exact ⟨_,h,h.nonempty B.no_loops d⟩

theorem Sides.decompose (B : G.Sides) :
    ∃ F : Fin G.maxDegree → Set E, (∀ i, G.Matching (F i)) ∧
      Pairwise (fun i j => Disjoint (F i) (F j)) ∧ (⋃ i, F i) = univ := by
  obtain ⟨_,h,n⟩ := (B.equitable_iff le_rfl).mpr B.no_loops.max_le_size
  exact ⟨_,n,h.1.disjoint,h.1.cover⟩

theorem one_edge_exception : (pathGraph 1).Bipartite ∧ (pathGraph 1).maxDegree ≤ 2 ∧
    ¬ ∃ F : Fin 2 → Set (Fin 1), (pathGraph 1).MatchingPartition F ∧ ∀ i, (pathGraph 1).Matching (F i) := by
  have b : (pathGraph 1).Bipartition (fun i => decide (i.val = 1)) := by
    simp only [Bipartition,Function.Surjective,Adj,pathGraph]
    decide +kernel
  have s := Sides.ofPart b
  have a : (pathGraph 1).size = 1 := Fintype.card_fin _
  refine ⟨⟨_,b⟩,s.no_loops.max_le_size.trans (by omega),?_⟩
  rintro ⟨_,h,m⟩
  have k := h.necessary (fun i => (m i).2.1)
  omega

end Xu.UGraph
