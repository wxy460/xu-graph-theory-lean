import XuGraph.Chapter04.LevelLabels
import XuGraph.Chapter04.UncutRectangle

namespace Xu.Tiling.Squared
noncomputable section
open Finset
open scoped Classical
variable {E : Type*} [Fintype E] (R : Squared E)

def foremost := univ.filter fun i =>
  ∀ j, (R.tile j).top = (R.tile i).top → (R.tile i).left ≤ (R.tile j).left

def heights := univ.image R.ordinate

theorem top_witness (i : E) :
    ∃ j ∈ R.foremost, (R.tile j).top = (R.tile i).top := by
  let U := univ.filter fun k => (R.tile k).top = (R.tile i).top
  obtain ⟨j,p,q⟩ := exists_min_image U (fun k => (R.tile k).left)
    (show U.Nonempty from ⟨i,by simp [U]⟩)
  have h := (mem_filter.mp p).2
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,fun k s =>
    q k (mem_filter.mpr ⟨mem_univ _,s.trans h⟩)⟩,h⟩

theorem top_zero : ∃ j, (R.tile j).top = 0 := by
  obtain ⟨j,⟨m,_,_,u,_⟩,_⟩ :=
    R.tiling.unique le_rfl R.tiling.wide le_rfl R.tiling.tall
  exact ⟨j,le_antisymm u (R.tiling.fits j m).2.2.2.1⟩

theorem after_bottom (i : E) (h : (R.tile i).bottom ≠ R.height) :
    ∃ j, (R.tile j).top = (R.tile i).bottom := by
  obtain ⟨a,b,c,d,e⟩ := R.tiling.fits i (mem_univ _)
  have x : (R.tile i).left < (R.tile i).right := lt_add_of_pos_right _ a
  have y : (R.tile i).top < (R.tile i).bottom := lt_add_of_pos_right _ a
  obtain ⟨j,⟨m,f,g,k,l⟩,_⟩ :=
    R.tiling.unique b (x.trans_le c) (d.trans y.le) (lt_of_le_of_ne e h)
  refine ⟨j,k.antisymm (le_of_not_gt fun p => ?_)⟩
  have w := max_lt y p
  have eq := R.tiling.disjoint (mem_univ i) m
    ⟨le_rfl,x,le_max_left _ _,w⟩ ⟨f,g,le_max_right _ _,w.trans l⟩
  exact l.ne (congrArg (fun v => (R.tile v).bottom) eq)

theorem height_bound : #R.heights ≤ #R.foremost + 1 := by
  have sub : R.heights ⊆ insert R.height (R.foremost.image fun k => (R.tile k).top) := by
    rintro w p
    obtain ⟨⟨q,b⟩,_,rfl⟩ := mem_image.mp p
    by_cases h : R.ordinate (q,b) = R.height
    · exact mem_insert.mpr (.inl h)
    obtain ⟨i,t⟩ : ∃ i, (R.tile i).top = R.ordinate (q,b) := by
      cases q with
      | none => cases b; exact R.top_zero; exact (h rfl).elim
      | some i => cases b; exact ⟨i,rfl⟩; exact R.after_bottom i h
    obtain ⟨j,m,z⟩ := R.top_witness i
    exact mem_insert.mpr (.inr (mem_image.mpr ⟨j,m,z.trans t⟩))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))

theorem heights_size [Fintype (Set.range R.ordinate)] :
    Fintype.card (Set.range R.ordinate) = #R.heights := by
  have h : Set.range R.ordinate = ↑R.heights := by ext x; simp [heights]
  exact Fintype.card_congr (Equiv.setCongr h) |>.trans (Fintype.card_coe _)

theorem simultaneous (i : E) (h : i ∈ R.foremost) (k : i ∈ R.swap.foremost) :
    (R.tile i).left = 0 ∧ (R.tile i).top = 0 := by
  let x := (R.tile i).left
  let y := (R.tile i).top
  have hx : ∀ j, (R.tile j).top = y → x ≤ (R.tile j).left := (mem_filter.mp h).2
  have hy : ∀ j, (R.tile j).left = x → y ≤ (R.tile j).top := (mem_filter.mp k).2
  let f := fun j => jump (R.tile j).left (R.tile j).right x *
    jump (R.tile j).top (R.tile j).bottom y
  have nonneg (j : E) (_ : j ∈ univ) : 0 ≤ f j := by
    have pos := R.side_pos j
    have a : (R.tile j).right = x → (R.tile j).top ≠ y :=
      fun u v => (lt_add_of_pos_right _ pos).not_ge (u ▸ hx j v)
    have b : (R.tile j).bottom = y → (R.tile j).left ≠ x :=
      fun u v => (lt_add_of_pos_right _ pos).not_ge (u ▸ hy j v)
    unfold f jump
    split_ifs <;> norm_num
    all_goals tauto
  have t : f i = 1 := by
    have a : (R.tile i).right ≠ x := (lt_add_of_pos_right _ (R.side_pos i)).ne'
    have b : (R.tile i).bottom ≠ y := (lt_add_of_pos_right _ (R.side_pos i)).ne'
    simp [f,jump,a,b,show (R.tile i).left = x from rfl,show (R.tile i).top = y from rfl]
  have p := single_le_sum nonneg (mem_univ i)
  rw [t] at p
  have r : 1 ≤ jump 0 R.width x * jump 0 R.height y :=
    (R.tiling.cover.corners x y) ▸ p
  obtain ⟨c,_,d,_,e⟩ := R.tiling.fits i (mem_univ _)
  have wx : R.width ≠ x := (lt_of_lt_of_le (lt_add_of_pos_right _ c) d).ne'
  have wy : R.height ≠ y := (lt_of_lt_of_le (lt_add_of_pos_right _ c) e).ne'
  simp only [jump,if_neg wx,if_neg wy,sub_zero] at r
  split_ifs at r <;> first | exact ⟨by symm; assumption,by symm; assumption⟩ | norm_num at r

theorem height_sum : #R.heights + #R.swap.heights ≤ R.order + 3 := by
  have one : #(R.foremost ∩ R.swap.foremost) ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨a,b⟩ := R.simultaneous i (mem_inter.mp hi).1 (mem_inter.mp hi).2
    obtain ⟨c,d⟩ := R.simultaneous j (mem_inter.mp hj).1 (mem_inter.mp hj).2
    have p := Tile.inside_corner _ (R.side_pos j)
    rw [c.trans a.symm,d.trans b.symm] at p
    exact R.tiling.disjoint (mem_univ _) (mem_univ _) (Tile.inside_corner _ (R.side_pos i)) p
  have u : #(R.foremost ∪ R.swap.foremost) ≤ R.order := card_le_univ _
  have s := card_union_add_card_inter R.foremost R.swap.foremost
  have x := R.height_bound
  have y := R.swap.height_bound
  omega

end
end Xu.Tiling.Squared
