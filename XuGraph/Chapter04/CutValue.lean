import XuGraph.Chapter04.Flow
import XuGraph.Chapter02.CutCycleSpaces

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
variable {V E : Type*}

namespace DGraph
variable (D : DGraph V E) [Fintype E] [DecidableEq V]

def divergence (f : E → ℝ) (v : V) :=
  ∑ e, ((if D.tail e = v then f e else 0) - (if D.head e = v then f e else 0))

theorem total_divergence (f : E → ℝ) (S : Set V) [Fintype S] :
    (∑ v ∈ S.toFinset, D.divergence f v) = D.outWeight f S - D.inWeight f S := by
  rw [outWeight,inWeight,← sum_sub_distrib]
  unfold divergence
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;> simp [Leaves,Enters,a,b]

theorem divergence_at (f : E → ℝ) (v : V) :
    D.divergence f v = D.outWeight f {v} - D.inWeight f {v} := by
  simpa using D.total_divergence f {v}

theorem divergence_incidence (f : E → ℝ) (v : V) :
    D.divergence f v = (D.realIncidence *ᵥ f) v := by
  rw [divergence_at,incidence_flow]

end DGraph

namespace CapacityNetwork
variable (N : CapacityNetwork V E)

def Bounded (f : E → ℝ) := ∀ a, 0 ≤ f a ∧ f a ≤ N.weight a

def Tight (f : E → ℝ) (S : Set V) :=
  (∀ a, N.graph.Leaves S a → f a = N.weight a) ∧ (∀ a, N.graph.Enters S a → f a = 0)

def Cut.join (C B : N.Cut) : N.Cut :=
  ⟨C.side ∪ B.side,.inl C.start,fun h => h.elim C.stop B.stop⟩

def Cut.meet (C B : N.Cut) : N.Cut :=
  ⟨C.side ∩ B.side,⟨C.start,B.start⟩,fun h => C.stop h.1⟩

theorem tight_union {S T : Set V} {f : E → ℝ} (h : N.Tight f S) (k : N.Tight f T) :
    N.Tight f (S ∪ T) := by
  unfold Tight DGraph.Leaves DGraph.Enters at *
  simp only [Set.mem_union]
  constructor <;> intro a g <;> grind

theorem tight_inter {S T : Set V} {f : E → ℝ} (h : N.Tight f S) (k : N.Tight f T) :
    N.Tight f (S ∩ T) := by
  unfold Tight DGraph.Leaves DGraph.Enters at *
  simp only [Set.mem_inter_iff]
  constructor <;> intro a g <;> grind

variable [Fintype E] [DecidableEq V]

def Conserved (f : E → ℝ) :=
  ∀ v, v ≠ N.source → v ≠ N.sink → N.graph.outWeight f {v} = N.graph.inWeight f {v}

theorem flow_iff (f : E → ℝ) : N.Flow f ↔ N.Bounded f ∧ N.Conserved f := by
  change _ ∧ (∀ v, _ → _ → N.graph.divergence f v = 0) ↔ _
  simp only [Bounded,Conserved,DGraph.divergence_at,sub_eq_zero]

theorem zero_flow : N.Flow 0 := by
  refine ⟨fun e => ⟨le_rfl,N.nonneg e⟩,fun v _ _ => ?_⟩
  simp [net]

variable [Fintype V]

theorem cut_value {f : E → ℝ} (hf : N.Flow f) (C : N.Cut) :
    N.value f = N.graph.outWeight f C.side - N.graph.inWeight f C.side := by
  rw [← DGraph.total_divergence]
  symm
  apply sum_eq_single_of_mem N.source (Set.mem_toFinset.mpr C.start)
  intro v m k
  exact hf.2 v k (fun h => C.stop (h ▸ Set.mem_toFinset.mp m))

theorem equality_iff {f : E → ℝ} (hf : N.Flow f) (C : N.Cut) :
    N.value f = N.capacity C ↔ N.Tight f C.side := by
  rw [N.cut_value hf C,capacity,DGraph.outWeight,DGraph.inWeight,← sum_sub_distrib]
  have le (a) (_ : a ∈ (univ : Finset E)) :
      (if N.graph.Leaves C.side a then f a else 0) -
      (if N.graph.Enters C.side a then f a else 0) ≤
      (if N.graph.Leaves C.side a then N.weight a else 0) := by
    have := hf.1 a
    split_ifs <;> linarith
  rw [sum_eq_sum_iff_of_le le]
  have no (e) (h : N.graph.Leaves C.side e) (k : N.graph.Enters C.side e) := k.1 h.1
  constructor
  · intro h
    refine ⟨fun a t => ?_,fun a t => ?_⟩
    · simpa [t,show ¬ N.graph.Enters C.side a from no _ t] using h a (mem_univ _)
    simpa [t,show ¬ N.graph.Leaves C.side a from fun g => no a g t] using h a (mem_univ _)
  intro h e _
  split_ifs with i j j
  · exact (no _ i j).elim
  · simp [h.1 _ i]
  · simp [h.2 _ j]
  simp

end CapacityNetwork
end
end Xu
