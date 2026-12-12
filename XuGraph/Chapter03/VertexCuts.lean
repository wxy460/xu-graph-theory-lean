import XuGraph.Chapter03.BinaryBasis

namespace Xu.UGraph
open Finset
open scoped symmDiff
noncomputable section
variable {V E W : Type*} (G : UGraph V E) [Fintype E]

def vertexCuts (x : V) := G.cutFin {x}

theorem mem_vertexCuts {e : E} {x y : V} (t : G.ends e = s(x,y)) (v : V) :
    e ∈ G.vertexCuts v ↔ ¬(x = v ↔ y = v) :=
  G.mem_cutFin.trans (G.sides t)

theorem cutFin_compl (S : Set V) : G.cutFin Sᶜ = G.cutFin S := by
  ext e
  rw [G.mem_cutFin,G.mem_cutFin,G.sides (G.at_pair e).symm,G.sides (G.at_pair e).symm]
  simp only [Set.mem_compl_iff]
  tauto

variable [DecidableEq V] [DecidableEq E]

theorem vertex_sum (S : Finset V) : binarySum G.vertexCuts S = G.cutFin S := by
  induction S using Finset.induction_on with
  | empty =>
    rw [binarySum_empty]
    ext e
    simp [G.mem_cutFin,cut,between]
  | @insert i S m ih =>
    rw [binarySum_insert m,ih]
    have h : (↑(insert i S) : Set V) = {i} ∆ (S : Set V) := by
      ext v
      simp only [mem_coe,mem_insert,Set.mem_symmDiff,Set.mem_singleton_iff]
      grind
    ext e
    rw [mem_symmDiff,vertexCuts,G.mem_cutFin,G.mem_cutFin,G.mem_cutFin,h,G.cut_symmDiff,
      Set.mem_symmDiff]

theorem vertex_filter {e : E} {x y : V} (t : G.ends e = s(x,y)) (d : x ≠ y)
    (S : Finset V) : S.filter (fun v => e ∈ G.vertexCuts v) = S ∩ {x,y} := by
  ext v
  rw [mem_filter,G.mem_vertexCuts t,mem_inter,mem_insert,mem_singleton]
  grind

theorem thin_cuts (S : Finset V) : Thin G.vertexCuts S := by
  intro e
  let x := G.startAt e
  let y := G.finishAt e
  have t : G.ends e = s(x,y) := (G.at_pair e).symm
  unfold occurrences
  by_cases i : x = y
  · simp [G.mem_vertexCuts t,i]
  rw [G.vertex_filter t i]
  exact (card_le_card inter_subset_right).trans (card_pair i).le

variable [Fintype V]

theorem cuts_twice (l : ∀ e, ¬G.Loop e) (e : E) : occurrences G.vertexCuts univ e = 2 := by
  have d : G.startAt e ≠ G.finishAt e := fun h =>
    l e (by rw [Loop,← G.at_pair];exact Sym2.mk_isDiag_iff.mpr h)
  rw [occurrences,G.vertex_filter (G.at_pair e).symm d,univ_inter,card_pair d]

theorem generate_cuts (r : V) {B : Finset E} (w : G.CutEdges B) :
    GeneratedBy G.vertexCuts (univ.erase r) B := by
  classical
  obtain ⟨S,s⟩ := w
  have k : G.cutFin S = B := by ext e;rw [G.mem_cutFin,s]
  obtain ⟨T,n,t⟩ : ∃ T : Set V, r ∉ T ∧ G.cutFin T = B := by
    by_cases h : r ∈ S
    · exact ⟨Sᶜ,by simp [h],(G.cutFin_compl S).trans k⟩
    exact ⟨S,h,k⟩
  refine ⟨T.toFinset,fun x m => mem_erase.mpr ⟨?_,mem_univ _⟩,?_⟩
  · rintro rfl
    exact n (Set.mem_toFinset.mp m)
  rw [G.vertex_sum,Set.coe_toFinset,t]

theorem independent_cuts (r : V) (k : G.Connected) {S : Finset V} (s : S ⊆ univ.erase r)
    (t : binarySum G.vertexCuts S = ∅) : S = ∅ := by
  rw [G.vertex_sum] at t
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨x,m⟩
  have n : r ∉ S := fun a => (mem_erase.mp (s a)).1 rfl
  obtain ⟨e,h⟩ := G.connected_iff_cut.mp k S ⟨x,m⟩ ⟨r,n⟩
  exact notMem_empty e (t ▸ G.mem_cutFin.mpr h)

end
end Xu.UGraph
