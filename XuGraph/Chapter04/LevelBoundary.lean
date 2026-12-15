import XuGraph.Chapter04.LevelMatch

namespace Xu.Tiling
open Finset
noncomputable section
open LevelSearch
variable {E V : Type*} [Fintype E] {R : Squared E} {n m r : ℕ}

namespace Squared

theorem side_lt_of_square (h : R.IsSquare) (i : E) : (R.tile i).side < R.width := by
  classical
  haveI : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp R.count
  obtain ⟨j,e⟩ := exists_ne i
  have t : 0 < ∑ x ∈ univ.erase i, (R.tile x).side ^ 2 := by
    exact sum_pos (fun x _ => pow_pos (R.side_pos x) _) ⟨j,mem_erase.mpr ⟨e,mem_univ j⟩⟩
  have b := R.area
  rw [← add_sum_erase _ _ (mem_univ i),← show R.width = R.height from h] at b
  have m := R.tiling.wide
  nlinarith

theorem side_lt_of_simple (h : R.Simple) (k : 3 ≤ R.order) (i : E) :
    (R.tile i).side < R.width := by
  obtain ⟨_,a,b,_⟩ := R.tiling.fits i (mem_univ i)
  have j : 0 < (R.tile i).left ∨ (R.tile i).right < R.width :=
    R.swap.not_full (R.swap_simple h) k i
  unfold Tile.right at *
  rcases j with j|j <;> linarith

namespace Wiring
variable (L : R.Wiring V) [DecidableEq V]

theorem terminals (h : ∀ i, (R.tile i).side < R.width) :
    2 ≤ L.graph.outDegree L.source ∧ 2 ≤ L.graph.inDegree L.sink := by
  classical
  constructor
  · by_contra! l
    have q := L.pos_out L.distinct
    have g : L.graph.outDegree L.source = 1 := by omega
    rw [DGraph.outDegree,← card_filter] at g
    obtain ⟨i,m⟩ := card_eq_one.mp g
    have z := L.outflow
    rw [DGraph.divergence,sum_sub_distrib,← sum_filter,m,sum_singleton,← sum_filter] at z
    have v : 0 ≤ ∑ i ∈ univ.filter (fun i => L.graph.head i = L.source), R.current i :=
      sum_nonneg fun i _ => (R.side_pos i).le
    have w : R.current i < R.width := h i
    linarith
  by_contra! l
  have q := L.pos_in L.distinct.symm
  have g : L.graph.inDegree L.sink = 1 := by omega
  rw [DGraph.inDegree,← card_filter] at g
  obtain ⟨i,m⟩ := card_eq_one.mp g
  have z := L.inflow
  rw [DGraph.divergence,sum_sub_distrib,← sum_filter,← sum_filter,m,sum_singleton] at z
  have v : 0 ≤ ∑ i ∈ univ.filter (fun i => L.graph.tail i = L.sink), R.current i :=
    sum_nonneg fun i _ => (R.side_pos i).le
  have w : R.current i < R.width := h i
  linarith

end Wiring

theorem project_two {keep : Bands → Bool} (p : R.Perfect) (k : R.order = m)
    (t : ∀ i, (R.tile i).side < R.width)
    (h : ∀ j, 0 < j → 3 * (j-1) + 4 ≤ 2*m → AllFound keep m j 2) :
    ∃ B, keep B ∧ ∃ d, R.Projection B d := by
  classical
  letI : Fintype (Set.range R.ordinate) := Fintype.ofFinite _
  obtain ⟨u,v⟩ := R.levels.terminals t
  exact R.levels.classified p (fun _ _ h => h) k u v h

end Squared
end

end Xu.Tiling
