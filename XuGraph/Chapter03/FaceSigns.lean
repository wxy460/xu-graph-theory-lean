import XuGraph.Chapter03.RimCheck

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E I : Type*} {G : UGraph V E} {C : Finset E} [Fintype V] [Fintype E]

omit [Fintype E] in
theorem HamiltonEdges.incident (h : G.HamiltonEdges C) (v : V) :
    ∃ e ∈ C, G.Inc e v := by
  obtain ⟨⟨x,p,h,m⟩,n⟩ := h
  have a : C = p.edges.toFinset := by ext i;rw [List.mem_toFinset,m]
  rw [a,List.toFinset_card_of_nodup h.2.2] at n
  obtain ⟨e,s,y,t⟩ := p.closed_incident h.1 ((Chain.HamiltonCycle.of_length h n).2 v)
  exact ⟨e,(m _).mpr s,by rw [Inc,t];simp⟩

namespace Representation
variable (R : G.PlaneGraph) [Fintype I]

theorem opposite_regions (c : Chain.CycleEdges G.step C) {e : E} (m : e ∈ C)
    {U B : R.Face} (u : e ∈ R.boundary U) (b : e ∈ R.boundary B) (n : U ≠ B) :
    R.projection C U ≠ R.projection C B := by
  have d := (R.projection_diff c e).mpr m
  rcases (R.sides _ _).mp u with rfl|rfl <;> rcases (R.sides _ _).mp b with rfl|rfl
  · exact (n rfl).elim
  · exact d
  · exact d.symm
  exact (n rfl).elim

theorem signs (h : G.HamiltonEdges C) (g : I ≃ R.Face) (j : I) :
    ∃ σ : I → ℤ, σ j = 1 ∧ (∀ i, σ i = 1 ∨ σ i = -1) ∧
      (∀ i k, i ≠ k → ∀ e ∈ C, e ∈ R.boundary (g i) → e ∈ R.boundary (g k) → σ i + σ k = 0) ∧
      ∑ i, ((R.faceDegree (g i) : ℤ) - 2) * σ i = 0 := by
  let W := R.projection C (g j)
  obtain ⟨B,n,_⟩ := (Nat.card_eq_two_iff' W).mp (R.cycle_regions h.1)
  let f : R.Face → ℤ := fun U => if R.projection C U = W then 1 else -1
  refine ⟨fun i => f (g i),if_pos rfl,fun i => by dsimp only [f];split <;> simp,?_,?_⟩
  · intro i k l e m u b
    have d := R.opposite_regions h.1 m u b (g.injective.ne l)
    rcases R.across h.1 n (R.projection C (g i)) with a|a
    · simp [f,a,show R.projection C (g k) ≠ W from fun t => d (a.trans t.symm)]
    have z := (R.across h.1 n (R.projection C (g k))).resolve_right fun t => d (a.trans t.symm)
    simp [f,a,z,n]
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  rw [g.sum_comp (fun U => ((R.faceDegree U : ℤ) - 2) * f U)]
  have w := congrArg₂ (· - ·) (R.side_weight h W) (R.side_weight h B)
  dsimp only at w
  rw [sub_self,sideFaces,sideFaces,sum_filter,sum_filter,← sum_sub_distrib] at w
  refine Eq.trans (sum_congr rfl fun U _ => ?_) w
  rcases R.across h.1 n (R.projection C U) with a|a
  · simp [f,a,Ne.symm n]
  simp [f,a,n]

end Representation
end
end Xu.UGraph
