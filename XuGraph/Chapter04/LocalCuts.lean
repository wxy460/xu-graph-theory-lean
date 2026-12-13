import XuGraph.Chapter04.CutFamilies

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E) [Fintype E] {x y : V}

theorem cut_card (S : Set V) :
    (G.cutFin S).card = ∑ e, if e ∈ G.cut S then 1 else 0 := by
  rw [← card_filter]
  congr 1

theorem trivial_cut [DecidableEq V] (a : ∀ e, ¬ G.Loop e) (x : V) :
    (G.cutFin {x}).card = G.degree x := by
  rw [G.cut_card,degree]
  apply sum_congr rfl
  intro e _
  obtain ⟨⟨u,v⟩,m⟩ := Sym2.mk_surjective (G.ends e)
  have h : G.ends e = s(u,v) := m.symm
  have w := a e
  simp [Loop,h] at w
  by_cases i : u = x <;> by_cases j : v = x <;> simp [G.sides h,h,multiplicity,i,j]
  grind

theorem universal_cut : (G.cutFin Set.univ).card = 0 := by
  rw [G.cut_card]
  apply sum_eq_zero
  exact fun _ _ => if_neg (by rintro ⟨_,_,_,m,_⟩; exact m trivial)

variable [Fintype V]

theorem min_side (d : x ≠ y) : ∃ S : Set V, x ∈ S ∧ y ∉ S ∧
    (G.cutFin S).card = Chain.eta G.step x y := by
  obtain ⟨S,h⟩ := G.symmetric.min_out_exists d
  exact ⟨S,h.1,h.2.1,by rw [G.symmetric_eta d,G.symmetric.edge_menger d,
    G.symmetric.min_out_eq h,G.symmetric_cut]⟩

theorem eta_cut {S : Set V} (a : x ∈ S) (b : y ∉ S) :
    Chain.eta G.step x y ≤ (G.cutFin S).card :=
  (G.eta_iff (fun h : x = y => b (h ▸ a)) _).mp le_rfl S a b

theorem eta_reverse_le (d : x ≠ y) : Chain.eta G.step x y ≤ Chain.eta G.step y x := by
  obtain ⟨S,i,j,m⟩ := G.min_side d.symm
  rw [← m,← G.cut_symmetric.compl]
  exact G.eta_cut j (fun a => a i)

theorem eta_symm (x y : V) : Chain.eta G.step x y = Chain.eta G.step y x := by
  rcases eq_or_ne x y with rfl|d
  · rfl
  exact le_antisymm (G.eta_reverse_le d) (G.eta_reverse_le d.symm)

theorem eta_degree [DecidableEq V] (a : ∀ e, ¬ G.Loop e) (d : x ≠ y) :
    Chain.eta G.step x y ≤ min (G.degree x) (G.degree y) := by
  rw [← G.trivial_cut a,← G.trivial_cut a]
  exact le_min (G.eta_cut rfl (Ne.symm d)) (by rw [G.eta_symm];exact G.eta_cut rfl d)

end Xu.UGraph
