import XuGraph.Chapter03.SmallDegrees
import XuGraph.Chapter03.StraightReduction

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E}

theorem simple_of_girth (g : 3 ≤ Chain.girth G.step) : G.Simple := by
  have l (e) : ¬G.Loop e := by
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = G.ends e at h
    rw [Loop,← h,Sym2.mk_isDiag_iff]
    rintro rfl
    let p : G.Walk x x := .cons e h.symm (.nil _)
    have b := Chain.girth_le (show Chain.CycleLength G.step 1 from
      ⟨x,p,by simp [Chain.IsCycle,Chain.Trail,p,Chain.vertices,Chain.length,Chain.edges],rfl⟩)
    exact (by decide : ¬(3 : ℕ) ≤ 1) (ENat.coe_le_coe.mp (g.trans b))
  refine ⟨l,fun e f eq => ?_⟩
  by_contra n
  obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at h
  have ne : x ≠ y := by
    have t := l e
    rwa [Loop,← h,Sym2.mk_isDiag_iff] at t
  let p : G.Walk x x := .cons e h.symm (.cons f (eq.symm.trans (h.symm.trans (Sym2.eq_swap ..))) (.nil _))
  have b := Chain.girth_le (show Chain.CycleLength G.step 2 from
    ⟨x,p,by simp [Chain.IsCycle,Chain.Trail,p,Chain.vertices,Chain.length,Chain.edges,n,ne.symm],rfl⟩)
  exact (by decide : ¬(3 : ℕ) ≤ 2) (ENat.coe_le_coe.mp (g.trans b))

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem size_le_removed (G : UGraph V E) (S : Finset V) :
    G.size ≤ (∑ x ∈ S, G.degree x) + (G.internalEdges Sᶜ).card := by
  have u := G.cut_degree_sum S
  have v := G.cut_degree_sum Sᶜ
  have t := sum_add_sum_compl S G.degree
  rw [G.handshaking] at t
  have eq : G.cutFin ↑(Sᶜ) = G.cutFin S := by
    ext e
    rw [G.mem_cutFin,G.mem_cutFin,coe_compl,G.complement_cut]
  rw [eq] at v
  omega

def DistantTwos (G : UGraph V E) :=
  ∀ x y, x ≠ y → G.degree x = 2 → G.degree y = 2 → 3 ≤ G.distance x y

theorem DistantTwos.remaining (h : G.DistantTwos) (n : 4 ≤ G.order) (s : G.Simple) :
    3 ≤ ((G.degreeClass 2)ᶜ).card := by
  let S := G.degreeClass 2
  have left : ∀ x ∈ S, G.lastSet x ⊆ Sᶜ := by
    intro x m y a
    rw [mem_compl]
    intro b
    have e := (mem_filter.mp a).2
    have t := h x y (distinct_adj s e) (mem_filter.mp m).2 (mem_filter.mp b).2
    have u : G.distance x y ≤ 1 := Chain.distance_one.mpr (.inr e)
    exact (by decide : ¬(3 : ℕ∞) ≤ 1) (t.trans u)
  rcases lt_or_ge 1 S.card with a|a
  · obtain ⟨x,m,y,r,k⟩ := one_lt_card.mp a
    have v : (G.lastSet y).card = 2 := (G.lastSet_card s y).trans (mem_filter.mp r).2
    obtain ⟨w,j⟩ := card_pos.mp (show 0 < (G.lastSet y).card by omega)
    have no : w ∉ G.lastSet x := by
      intro c
      have t := h x y k (mem_filter.mp m).2 (mem_filter.mp r).2
      have l : G.distance x w ≤ 1 := Chain.distance_one.mpr (.inr (mem_filter.mp c).2)
      have l' : G.distance w y ≤ 1 := Chain.distance_one.mpr (.inr (G.adj_symm (mem_filter.mp j).2))
      exact (by decide : ¬(3 : ℕ∞) ≤ 1 + 1)
        (t.trans ((Chain.triangle G.step x w y).trans (add_le_add l l')))
    have le := card_le_card (insert_subset (left y r j) (left x m))
    rw [card_insert_of_notMem no,G.lastSet_card s,(mem_filter.mp m).2] at le
    exact le
  change 3 ≤ (Sᶜ).card
  rw [card_compl]
  unfold order at n
  omega

theorem Representation.two_bound (R : G.PlaneGraph) (n : 4 ≤ G.order) (c : G.Connected)
    (g : 3 ≤ Chain.girth G.step) (t : G.DistantTwos) :
    3*R.faceCount + (G.degreeClass 2).card ≤ 2*G.size := by
  have a := t.remaining n (simple_of_girth g)
  have b := Planar.internal_bound (G := G) ⟨R⟩ (simple_of_girth g) _ a
  have d := G.size_le_removed (G.degreeClass 2)
  have k : ∑ x ∈ G.degreeClass 2, G.degree x = (G.degreeClass 2).card * 2 := by
    rw [sum_congr (s₁ := G.degreeClass 2) (f := G.degree) rfl (g := fun _ => 2) (fun x m => (mem_filter.mp m).2),sum_const,smul_eq_mul]
  rw [k] at d
  have e := R.euler c
  rw [card_compl] at a b
  unfold order at n e
  omega

end
end Xu.UGraph
