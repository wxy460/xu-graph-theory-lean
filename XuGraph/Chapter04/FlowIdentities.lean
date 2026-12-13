import XuGraph.Chapter04.BookFlows

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {n m : ℕ}

namespace CapacityNetwork
variable (N : CapacityNetwork V E) {f : E → ℝ}

theorem remaining_enter {a : E × Bool} (h : N.Bounded f)
    (k : N.graph.paired.Enters (N.Reachable f) a) :
    N.residual f a = N.weight a.1 := by
  rcases a with ⟨e,b⟩
  cases b
  · exact (N.residual_enter h e k).1
  exact (N.reachable_tight h).1 e ⟨k.2,k.1⟩

theorem no_both {p : N.graph.paired.DirectedWalk N.source N.sink}
    (h : p.Simple) (e : E) (i : (e,false) ∈ p.edges) : (e,true) ∉ p.edges := by
  intro j
  have t := N.graph.paired_simple p h
  have a := List.inj_on_of_nodup_map t i j (show (e,false).1 = (e,true).1 from rfl)
  cases a

theorem augmented_at {p : N.graph.paired.DirectedWalk N.source N.sink}
    (h : p.Simple) (f : E → ℝ) (e : E) :
    N.augment f p e = if (e,false) ∈ p.edges then f e + N.bottleneck f p
      else if (e,true) ∈ p.edges then f e - N.bottleneck f p else f e := by
  by_cases i : (e,false) ∈ p.edges
  · simp [augment,adjust,i,N.no_both h e i]
  by_cases j : (e,true) ∈ p.edges <;> simp [augment,adjust,i,j]

end CapacityNetwork

namespace FlowTable
variable (T : FlowTable n m)

theorem out_sum (f : Fin m → ℕ) (S : Finset (Fin (n+2))) :
    T.graph.outWeight (lift f) S = ↑(∑ i ∈ T.crossing S, f i) := by
  rw [DGraph.outWeight,crossing,sum_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  by_cases a : T.graph.Leaves S i
  · rw [if_pos a,if_pos (show (T.ends i).1 ∈ S ∧ (T.ends i).2 ∉ S from a)];rfl
  rw [if_neg a,if_neg (show ¬((T.ends i).1 ∈ S ∧ (T.ends i).2 ∉ S) from a),Nat.cast_zero]

theorem in_sum (f : Fin m → ℕ) (S : Finset (Fin (n+2))) :
    T.graph.inWeight (lift f) S = ↑(∑ i ∈ T.crossing Sᶜ, f i) := by
  rw [← out_sum,DGraph.inWeight,DGraph.outWeight]
  apply sum_congr rfl
  intro i _
  simp [DGraph.Leaves,DGraph.Enters]

end FlowTable

namespace Figure41
theorem internal_arc :
    (∑ v ∈ S, N.graph.outWeight flow {v}) = 14 ∧ N.graph.outWeight flow S = 8 ∧
    (∑ v ∈ S, N.graph.inWeight flow {v}) = 6 ∧ N.graph.inWeight flow S = 0 := by
  have out (v) : N.graph.outWeight flow {v} =
      ↑(∑ i ∈ network.crossing {v}, f i) := by
    simpa [N,FlowTable.network,flow] using network.out_sum f {v}
  have inn (v) : N.graph.inWeight flow {v} =
      ↑(∑ i ∈ network.crossing {v}ᶜ, f i) := by
    simpa [N,FlowTable.network,flow] using network.in_sum f {v}
  simp_rw [out,inn]
  change _ ∧ network.graph.outWeight (FlowTable.lift f) S = _ ∧ _ ∧
    network.graph.inWeight (FlowTable.lift f) S = _
  rw [network.out_sum,network.in_sum,← Nat.cast_sum,← Nat.cast_sum]
  norm_cast

theorem separate_sums :
    N.Flow flow ∧ (S : Set (Fin 8)).Nonempty ∧
      (∑ v ∈ S, N.graph.outWeight flow {v}) ≠ N.graph.outWeight flow S ∧
      (∑ v ∈ S, N.graph.inWeight flow {v}) ≠ N.graph.inWeight flow S := by
  obtain ⟨a,b,c,d⟩ := internal_arc
  exact ⟨optimum.1.1,⟨0,side.1⟩,by rw [a,b];norm_num,by rw [c,d];norm_num⟩

end Figure41
end
end Xu
