import XuGraph.Chapter04.UndirectedPostal

namespace Xu.UGraph
open Finset
open scoped symmDiff
variable {V E : Type*} (G : UGraph V E) {x : V} [DecidableEq V] [DecidableEq E]
    {F H C : Finset E}

theorem even_weight (d : E → ℝ) (h : ∀ B, Chain.CycleEdges G.step B → 0 ≤ ∑ i ∈ B, d i)
    (ev : G.EvenOn C) : 0 ≤ ∑ i ∈ C, d i := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with rfl|⟨e,m⟩
    · simp
    obtain ⟨B,sub,a,k⟩ := G.cycle_in_even ev m
    have lt : C \ B ⊂ C := ⟨sdiff_subset,fun s => (mem_sdiff.mp (s m)).2 a⟩
    have eq : C ∆ B = C \ B := by
      ext i
      rw [mem_symmDiff,mem_sdiff]
      exact ⟨fun u => u.elim id (fun v => (v.2 (sub v.1)).elim),Or.inl⟩
    have ev' := G.evenOn_closed ev (G.cycle_degree k).1
    rw [eq] at ev'
    rw [← sum_sdiff sub]
    exact add_nonneg (ih _ lt ev') (h B k)

omit [DecidableEq V] in
theorem repeat_toggle_cost (w : E → ℝ) (F B : Finset E) :
    (∑ i ∈ F ∆ B, w i) = (∑ i ∈ F, w i) +
      ((∑ i ∈ B, w i) - 2 * (∑ i ∈ B ∩ F, w i)) := by
  have a : F ∩ B ⊆ F ∪ B := Subset.trans inter_subset_left subset_union_left
  have b := sum_sdiff (f := w) a
  have t := sum_union_inter (s₁ := F) (s₂ := B) (f := w)
  rw [symmDiff_eq_sup_sdiff_inf,sup_eq_union,inf_eq_inter,inter_comm B F]
  linarith

def CycleHalf (w : E → ℝ) (F : Finset E) := ∀ C : Finset E,
  Chain.CycleEdges G.step C → 2 * (∑ e ∈ C ∩ F, w e) ≤ ∑ e ∈ C, w e

theorem half_on_even (w : E → ℝ) (h : G.CycleHalf w F) (ev : G.EvenOn C) :
    2 * (∑ e ∈ C ∩ F, w e) ≤ ∑ e ∈ C, w e := by
  let d := fun i => w i - 2 * (if i ∈ F then w i else 0)
  have delta (B : Finset E) : ∑ i ∈ B, d i = ∑ i ∈ B, w i -
      2 * (∑ i ∈ B ∩ F, w i) := by
    have a : B ∩ F = B.filter (· ∈ F) := by ext; simp
    rw [a,sum_filter]
    simp only [d,sum_sub_distrib,← mul_sum]
  exact sub_nonneg.mp ((delta C) ▸ G.even_weight d (fun B b =>
    by rw [delta];exact sub_nonneg.mpr (h B b)) ev : 0 ≤ (∑ i ∈ C, w i) -
    2 * (∑ i ∈ C ∩ F, w i))

variable [Fintype E]

theorem lightest_iff_cycle (w : E → ℝ) (ev : G.EvenOn Fᶜ) :
    G.LightestRepeats w F ↔ G.CycleHalf w F := by
  constructor
  · intro a C b
    have k := G.evenOn_closed ev (G.cycle_degree b).1
    have eq : Fᶜ ∆ C = (F ∆ C)ᶜ := by
      ext i
      simp only [mem_symmDiff,mem_compl]
      tauto
    rw [eq] at k
    have t := a.2 _ k
    rw [repeat_toggle_cost] at t
    linarith
  intro a
  refine ⟨ev,fun H k => ?_⟩
  have g := G.evenOn_closed ev k
  have eq : Fᶜ ∆ Hᶜ = F ∆ H := by
    ext i
    simp only [mem_symmDiff,mem_compl]
    tauto
  rw [eq] at g
  have t := repeat_toggle_cost w F (F ∆ H)
  rw [symmDiff_symmDiff_cancel_left] at t
  rw [t]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (G.half_on_even w a g))

theorem guan_criterion (p : G.Walk x x) (h : p.Postal) (w : E → ℝ) (pos : ∀ e, 0 < w e) :
    p.OptimalPost w ↔ (∀ e, p.edges.count e ≤ 2) ∧
      ∀ C, Chain.CycleEdges G.step C →
        2 * (∑ e ∈ C ∩ G.repeatedEdges p, w e) ≤ ∑ e ∈ C, w e := by
  rw [G.minimum_repeats p h w pos]
  have same : (∀ e, p.edges.count e ≤ 2) ↔ ∀ e, p.repeats e ≤ 1 := by
    apply forall_congr'
    intro e
    rw [h.count]
    omega
  rw [same]
  apply and_congr_right
  intro cap
  exact G.lightest_iff_cycle w ((G.single_repeat p cap).2 ▸ G.post_even p h)

theorem postman_iff (w : E → ℝ) (pos : ∀ e, 0 < w e) :
    Chain.Postman G.step w ↔ G.Connected := by
  constructor
  · rintro ⟨x,p,h⟩
    exact G.connected_of_post p h.1
  classical
  intro c
  let U := univ.filter (fun F : Finset E => G.EvenOn Fᶜ)
  have m : univ ∈ U := mem_filter.mpr ⟨mem_univ _,fun v => by simp [degreeOn]⟩
  obtain ⟨F,ev,le⟩ := exists_min_image U (fun F => ∑ i ∈ F, w i) ⟨_,m⟩
  obtain ⟨x⟩ := G.vertices
  obtain ⟨p,a,b⟩ := G.post_of_even c (mem_filter.mp ev).2 x
  have cap : ∀ i, p.repeats i ≤ 1 := by
    intro i; rw [b,singleCopies]; split <;> simp
  have t := (G.single_repeat p cap).2
  rw [b,odds_single] at t
  refine ⟨x,p,(G.minimum_repeats p a w pos).mpr ⟨cap,?_⟩⟩
  rw [← t]
  exact ⟨(mem_filter.mp ev).2,fun H k => le H (mem_filter.mpr ⟨mem_univ _,k⟩)⟩

end Xu.UGraph
