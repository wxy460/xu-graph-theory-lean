import XuGraph.Chapter04.TileAssembly
import XuGraph.Chapter04.TileGrid
import XuGraph.Chapter04.TileStrips

namespace Xu.Tiling
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} {t : E → Tile} {S : Finset E} {l r a b : ℝ}

theorem Tiles.swap (h : Tiles t S l r a b) :
    Tiles (fun i => (t i).swap) S a b l r := by
  refine ⟨h.tall,h.wide,fun i m => ?_,h.cover.transpose⟩
  obtain ⟨p,u,v,x,y⟩ := h.fits i m
  exact ⟨p,x,y,u,v⟩

namespace Squared
variable [Fintype E] (R : Squared E)

def swap : Squared E := ⟨R.height,R.width,fun i => (R.tile i).swap,R.count,R.tiling.swap⟩

theorem swap_simple (h : R.Simple) : R.swap.Simple := by
  rintro ⟨S,s,n,l,r,a,b,H⟩
  exact h ⟨S,s,n,_,_,_,_,H.swap⟩

theorem slice (S : Finset E) (lo : 0 ≤ a) (hi : b ≤ R.height) (p : a < b)
    (m : ∀ i ∈ S, a ≤ (R.tile i).top ∧ (R.tile i).bottom ≤ b)
    (n : ∀ i ∉ S, (R.tile i).bottom ≤ a ∨ b ≤ (R.tile i).top) :
    Tiles R.tile S 0 R.width a b := by
  refine ⟨R.tiling.wide,p,fun i mi => ?_,?_⟩
  · obtain ⟨e,f,g,_⟩ := R.tiling.fits i (mem_univ _)
    exact ⟨e,f,g,m i mi⟩
  intro x y
  rw [band_eq p.le]
  split
  next u =>
    rw [← band_in (lo.trans u.1) (u.2.trans_le hi),← R.tiling.cover]
    apply sum_subset (subset_univ S)
    intro i _ ni
    rw [Tile.footprint _ (R.side_pos i),if_neg]
    intro d
    exact (n i ni).elim (fun v => d.2.2.2.not_ge (v.trans u.1))
      (fun v => u.2.not_ge (v.trans d.2.2.1))
  next u =>
    rw [mul_zero]
    exact R.column_zero fun i mi e => u ⟨(m i mi).1.trans e.2.2.1,e.2.2.2.trans_le (m i mi).2⟩

theorem slice_card (h : R.Simple) {S : Finset E} (k : Tiles R.tile S l r a b)
    (m : S ≠ univ) : S.card = 1 := by
  obtain ⟨i,⟨p,_⟩,_⟩ := k.unique le_rfl k.wide le_rfl k.tall
  have q := card_pos.mpr (show S.Nonempty from ⟨i,p⟩)
  have z : ¬ 2 ≤ S.card := fun d =>
    h ⟨S,Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,m⟩,d,l,r,a,b,k⟩
  omega

theorem crosses (h : R.Simple) (n : 3 ≤ R.order) {y : ℝ} (a : 0 < y) (b : y < R.height) :
    ∃ i, (R.tile i).top < y ∧ y < (R.tile i).bottom := by
  by_contra! e
  let S := univ.filter (fun i => (R.tile i).top < y)
  have k : Tiles R.tile S 0 R.width 0 y := by
    apply R.slice S le_rfl b.le a
    · exact fun i m => ⟨(R.y_bounds (some i)).1,e i (mem_filter.mp m).2⟩
    exact fun i m => .inr (le_of_not_gt fun t => m (mem_filter.mpr ⟨mem_univ _,t⟩))
  have j : Tiles R.tile Sᶜ 0 R.width y R.height := by
    apply R.slice Sᶜ a.le le_rfl b
    · exact fun i m => ⟨le_of_not_gt fun t => (mem_compl.mp m) (mem_filter.mpr ⟨mem_univ _,t⟩),
        (R.y_bounds (some i)).2.2⟩
    intro i m
    exact .inl (e _ (mem_filter.mp (not_not.mp (mt mem_compl.mpr m))).2)
  obtain ⟨i,⟨p,_⟩,_⟩ := k.unique le_rfl k.wide le_rfl k.tall
  obtain ⟨o,⟨q,_⟩,_⟩ := j.unique le_rfl j.wide le_rfl j.tall
  have u := R.slice_card h k (fun t => mem_compl.mp q (t.symm ▸ mem_univ _))
  have v := R.slice_card h j (fun t => mem_compl.mp (t.symm ▸ mem_univ i : i ∈ Sᶜ) p)
  rw [card_compl] at v
  unfold order at n
  omega

theorem not_full (h : R.Simple) (n : 3 ≤ R.order) (i : E) :
    0 < (R.tile i).top ∨ (R.tile i).bottom < R.height := by
  by_contra! z
  have clear {x} (a : 0 < x) (b : x < R.width) (k : x = (R.tile i).left ∨ x = (R.tile i).right) :
      False := by
    obtain ⟨j,f,g⟩ := R.swap.crosses (R.swap_simple h) n a b
    change (R.tile j).left < x at f
    change x < (R.tile j).right at g
    have d : i ≠ j := by
      rintro rfl
      exact k.elim (fun e => f.ne e.symm) (fun e => g.ne e)
    have a' : (R.tile i).left ≤ x := k.elim (·.ge) (fun e => e.symm ▸ (R.above_left i).2.le)
    have b' : x ≤ (R.tile i).right := k.elim (fun e => e.symm ▸ (R.above_left i).2.le) (·.le)
    obtain ⟨_,_,_,l,r⟩ := R.tiling.fits j (mem_univ _)
    have m : (R.tile j).top < (R.tile j).bottom := lt_add_of_pos_right _ (R.side_pos j)
    rcases R.tiling.separated (mem_univ i) (mem_univ j) d with t|t|t|t
    · exact f.not_ge (b'.trans t)
    · exact g.not_ge (t.trans a')
    · exact m.not_ge (r.trans (z.2.trans t))
    exact m.not_ge (t.trans (z.1.trans l))
  obtain ⟨_,l,r,_⟩ := R.tiling.fits i (mem_univ _)
  have w := (R.above_left i).2
  have left : (R.tile i).left ≤ 0 :=
    le_of_not_gt fun c => clear c (w.trans_le r) (.inl rfl)
  have right : R.width ≤ (R.tile i).right :=
    le_of_not_gt fun c => clear (l.trans_lt w) c (.inr rfl)
  haveI : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp R.count
  obtain ⟨j,d⟩ := exists_ne i
  obtain ⟨p,u,v,q,g⟩ := R.tiling.fits j (mem_univ _)
  have c := (R.tile j).inside_corner p
  exact d (R.tiling.disjoint (mem_univ j) (mem_univ i) c
    ⟨left.trans u,c.2.1.trans_le (v.trans right),z.1.trans q,c.2.2.2.trans_le (g.trans z.2)⟩)

end Squared
end
end Xu.Tiling
