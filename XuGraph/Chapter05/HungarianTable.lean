import XuGraph.Chapter05.HungarianCost
import XuGraph.Chapter05.MatchTable
import XuGraph.Chapter05.MatchingPartition

namespace Xu
open Set

open scoped Classical in
theorem UGraph.PeakMatching.drop_one {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    {G : UGraph V E} {M : Set E} (m : G.PeakMatching M) :
    (G.off M).maxDegree + 1 = G.maxDegree := by
  classical
  haveI : Nonempty E := by obtain ⟨e,_⟩ := m.1.1.2.1;exact ⟨e⟩
  have t := G.peak_pos
  have u := m.remove (k := G.maxDegree - 1) (by omega)
  apply le_antisymm (by omega)
  refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ ?_
  intro x _
  have d := G.degree_off M x
  have b := (G.off M).degree_top x
  have v : (∑ f ∈ M.toFinset, UGraph.multiplicity x (G.ends f)) ≤ 1 := by
    by_cases i : G.Saturated M x
    · obtain ⟨e,j,w⟩ := i
      rw [Finset.sum_eq_single_of_mem e (mem_toFinset.mpr j),G.mult_inc m.1.1.1]
      · simp [w]
      intro f fM n
      have z : ¬G.Inc f x := fun g => n (m.1.1.free (mem_toFinset.mp fM) j g w)
      rw [G.mult_inc m.1.1.1]
      simp [z]
    have t : (∑ f ∈ M.toFinset, UGraph.multiplicity x (G.ends f)) = 0 := by
      apply Finset.sum_eq_zero
      intro f fM
      have n : ¬G.Inc f x := fun g => i ⟨_,mem_toFinset.mp fM,g⟩
      rw [G.mult_inc m.1.1.1]
      simp [n]
    omega
  omega

namespace MatchTable
open Hungarian
variable {n l : ℕ} (B : MatchTable n n l)

def execute (many : Bool) (M : Finset (Fin l)) :=
  run (fun e => (B.edges e).1) (fun e => (B.edges e).2)
    (List.finRange l) (List.finRange n) many M

def delta (x : Fin n ⊕ Fin n) :=
  ((Finset.univ : Finset (Fin l)).filter (fun e =>
    x = Sum.inl (B.edges e).1 ∨ x = Sum.inr (B.edges e).2)).card

def CheckPeak := ∀ x, (∀ y, B.delta y ≤ B.delta x) →
  ∃ e ∈ B.chosen, x = Sum.inl (B.edges e).1 ∨ x = Sum.inr (B.edges e).2

instance : Decidable B.CheckPeak := by unfold CheckPeak;infer_instance

variable [NeZero n]

theorem degree_delta (x : Fin n ⊕ Fin n) : B.G.degree x = B.delta x := by
  rw [delta,Finset.card_filter]
  cases x <;> simp [UGraph.degree,G,UGraph.multiplicity,eq_comm]

theorem peak (v : B.Valid) (h : B.CheckPeak) : B.G.PeakMatching (↑B.chosen) := by
  refine ⟨(B.optimal v).1,?_⟩
  intro x i
  obtain ⟨e,a,b⟩ := h x fun y => by
    rw [← B.degree_delta,← B.degree_delta,show B.G.degree x = B.G.maxDegree from i]
    exact B.G.degree_top _
  exact ⟨_,a,Sym2.mem_iff.mpr b⟩

theorem solves {M : Finset (Fin l)} (many : Bool) (m : B.G.FreeEdges (↑M)) :
    Execution (fun e => (B.edges e).1) (fun e => (B.edges e).2)
      (List.finRange l) (List.finRange n) many M (B.execute many M) :=
  run_correct many m (by simp) (by simp)

end MatchTable
end Xu
