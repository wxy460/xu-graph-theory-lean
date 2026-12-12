import XuGraph.Chapter03.FundamentalCover

namespace Xu.UGraph
open Finset
variable {V W E : Type*} {G : UGraph V E} {H : UGraph W E} {S T : Finset E}

def DualOn (G : UGraph V E) (H : UGraph W E) :=
  ∀ B, Chain.CycleEdges G.step B ↔ H.Bond B

theorem shrink_meeting (h : G.MeetsCuts S) : ∃ T ⊆ S, G.SpanningForest T := by
  classical
  let A := S.powerset.filter G.MeetsCuts
  have l : S ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),h⟩
  obtain ⟨T,k,p⟩ := exists_min_image A card ⟨_,l⟩
  obtain ⟨m,t⟩ := mem_filter.mp k
  have b := mem_powerset.mp m
  refine ⟨T,b,G.forest_on_iff.mpr ?_,G.components_eq_of_meets t⟩
  intro e n
  have j : ¬G.MeetsCuts (T.erase e) := fun y =>
    (card_lt_card (erase_ssubset n)).not_ge
      (p _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans b),y⟩))
  unfold MeetsCuts at j
  push Not at j
  obtain ⟨U,r,v⟩ := j
  have q (i) (a : i ∈ T) (z : i ∈ G.cut U) : i = e :=
    by_contra fun d => v _ (mem_erase.mpr ⟨d,a⟩) z
  obtain ⟨f,d,u⟩ := t U r
  exact ⟨U,fun i a => ⟨q i a,fun g => ((q f d u).trans g.symm) ▸ u⟩⟩

theorem spanning_minimal [Finite V] (s : G.SpanningForest S) (h : G.MeetsCuts T)
    (m : T ⊆ S) : S = T := by
  apply Subset.antisymm _ m
  intro e n
  obtain ⟨U,k⟩ := G.forest_on_iff.mp s.1 e n
  obtain ⟨i,a,b⟩ := h U ⟨e,(k e n).mpr rfl⟩
  exact (k _ (m a)).mp b ▸ a

variable [Fintype E] [DecidableEq E]

theorem DualOn.forest (d : G.DualOn H) (S : Finset E) :
    (G.onEdges S).Forest ↔ H.MeetsCuts Sᶜ := by
  rw [G.forest_no_cycle,H.meets_bonds,compl_compl]
  exact ⟨fun a B s m => a B s ((d B).mpr m),fun a C s m => a C s ((d C).mp m)⟩

theorem DualOn.spanning [Finite V] [Finite W] (d : G.DualOn H) (S : Finset E) :
    G.SpanningForest S ↔ H.SpanningForest Sᶜ := by
  constructor
  · intro h
    have b := (d.forest S).mp h.1
    refine ⟨H.forest_on_iff.mpr ?_,H.components_eq_of_meets b⟩
    intro e m
    obtain ⟨C,⟨c,s⟩,_⟩ := G.fundamental_cycle h (mem_compl.mp m)
    obtain ⟨U,k⟩ := ((d C).mp c).1.1
    refine ⟨U,fun i j => ?_⟩
    rw [← k]
    exact ⟨fun a => (mem_insert.mp (s a)).resolve_right (mem_compl.mp j),
      by rintro rfl;exact G.cycle_insertion h.1 c s⟩
  intro t
  obtain ⟨T,a,k⟩ := G.extend_forest ((d.forest S).mpr (H.same_components.mp t.2))
  have l : Sᶜ = Tᶜ := spanning_minimal t ((d.forest T).mp k.1) (fun _ w => mem_compl.mpr fun g => mem_compl.mp w (a g))
  rwa [compl_injective l]

theorem DualOn.reverse_forest [Finite V] [Finite W] (d : G.DualOn H) (S : Finset E) :
    (H.onEdges S).Forest ↔ G.MeetsCuts Sᶜ := by
  constructor
  · intro k
    obtain ⟨T,m,h⟩ := H.extend_forest k
    have u := (d.spanning Tᶜ).mpr (by rw [compl_compl];exact h)
    intro A b
    obtain ⟨e,i,a⟩ := G.same_components.mp u.2 A b
    exact ⟨e,mem_compl.mpr fun w => mem_compl.mp i (m w),a⟩
  intro k
  obtain ⟨T,m,h⟩ := shrink_meeting k
  apply H.forest_mono ((d.spanning T).mp h).1
  exact fun _ w => mem_compl.mpr fun g => mem_compl.mp (m g) w

theorem dual_of_forests (h : ∀ S, (G.onEdges S).Forest ↔ H.MeetsCuts Sᶜ) : G.DualOn H := by
  have q (S : Finset E) : (∃ C ⊆ S, Chain.CycleEdges G.step C) ↔ ∃ B ⊆ S, H.Bond B := by
    have l := not_congr (h S)
    rw [G.forest_no_cycle,H.meets_bonds,compl_compl] at l
    push Not at l
    exact l
  intro B
  constructor
  · intro c
    obtain ⟨D,s,k⟩ := (q B).mp ⟨B,Finset.Subset.refl _,c⟩
    obtain ⟨A,b,t⟩ := (q D).mpr ⟨D,Finset.Subset.refl _,k⟩
    have r := G.cycle_subset_eq c (b.trans s) t
    exact (Subset.antisymm s (r ▸ b)) ▸ k
  intro m
  obtain ⟨C,s,c⟩ := (q B).mpr ⟨B,Finset.Subset.refl _,m⟩
  obtain ⟨D,t,k⟩ := (q C).mp ⟨C,Finset.Subset.refl _,c⟩
  have l := m.2 D (t.trans s) k.1
  exact (Subset.antisymm s (l ▸ t)) ▸ c

omit [DecidableEq E] in
theorem DualOn.symm [Finite V] [Finite W] (h : G.DualOn H) : H.DualOn G := by
  classical
  exact dual_of_forests h.reverse_forest

end Xu.UGraph
