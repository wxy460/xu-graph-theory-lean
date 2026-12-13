import XuGraph.Chapter04.SliceRay
import XuGraph.Chapter04.SquaredRectangle

namespace Xu.Dissection
open Xu.Tiling Set
noncomputable section

def foot (t : Tile) (x y : ℝ) := t.left ≤ x ∧ x ≤ t.right ∧ t.top ≤ y ∧ y ≤ t.bottom
def deep (t : Tile) (x y : ℝ) := t.left < x ∧ x < t.right ∧ t.top < y ∧ y < t.bottom

theorem foot_closed (t : Tile) {f g : ℝ → ℝ} (a : Continuous f) (b : Continuous g) :
    IsClosed {z | foot t (f z) (g z)} := by
  simp only [foot,setOf_and]
  exact (isClosed_le continuous_const a).inter ((isClosed_le a continuous_const).inter
    ((isClosed_le continuous_const b).inter (isClosed_le b continuous_const)))

structure Floor {E : Type*} (t : E → Tile) (S : Set E) (p : Tile) : Prop where
  pos : 0 < p.side
  fits : ∀ i ∈ S, (t i).Fits p.left p.right p.top p.bottom
  small : ∀ i ∈ S, (t i).side < p.side
  cover : ∀ x y, foot p x y → ∃ i ∈ S, foot (t i) x y
  apart : ∀ i ∈ S, ∀ j ∈ S, ∀ x y, foot (t i) x y → deep (t j) x y → i = j

structure Lightest {E : Type*} (t : E → Tile) (S : Set E) (i : E) : Prop where
  mem : i ∈ S
  lt : ∀ j ∈ S, j ≠ i → (t i).side < (t j).side

def mirror (t : Tile) : Tile := ⟨-t.right,t.top,t.side⟩
def swap (t : Tile) : Tile := ⟨t.top,t.left,t.side⟩

theorem mirror_right (t) : (mirror t).right = -t.left := by simp [mirror,Tile.right]

theorem mirror_foot (t x y) : foot (mirror t) x y ↔ foot t (-x) y := by
  unfold foot
  rw [mirror_right]
  change (-t.right ≤ x ∧ x ≤ -t.left ∧ t.top ≤ y ∧ y ≤ t.bottom) ↔ _
  rw [neg_le,le_neg]
  tauto

theorem mirror_deep (t x y) : deep (mirror t) x y ↔ deep t (-x) y := by
  unfold deep
  rw [mirror_right]
  change (-t.right < x ∧ x < -t.left ∧ t.top < y ∧ y < t.bottom) ↔ _
  rw [neg_lt,lt_neg]
  tauto

theorem swap_foot (t x y) : foot (swap t) x y ↔ foot t y x :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩,fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩⟩

theorem swap_deep (t x y) : deep (swap t) x y ↔ deep t y x :=
  ⟨fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩,fun ⟨a,b,c,d⟩ => ⟨c,d,a,b⟩⟩

variable {E : Type*} {t : E → Tile} {S : Set E} {p : Tile} {i : E}

theorem Floor.mirror_floor (h : Floor t S p) : Floor (mirror ∘ t) S (mirror p) := by
  refine ⟨h.pos,?_,h.small,?_,?_⟩
  · intro j m
    obtain ⟨a,b,c,d,e⟩ := h.fits j m
    simp only [Function.comp_apply,Tile.Fits,mirror_right]
    exact ⟨a,neg_le_neg c,neg_le_neg b,d,e⟩
  · intro x y k
    obtain ⟨j,u,v⟩ := h.cover _ _ ((mirror_foot _ _ _).mp k)
    exact ⟨j,u,(mirror_foot _ _ _).mpr v⟩
  intro i m j n x y k l
  exact h.apart i m j n _ _ ((mirror_foot _ _ _).mp k) ((mirror_deep _ _ _).mp l)

theorem Floor.swap_floor (h : Floor t S p) : Floor (swap ∘ t) S (swap p) := by
  refine ⟨h.pos,?_,h.small,?_,?_⟩
  · intro j m
    obtain ⟨a,b,c,d,e⟩ := h.fits j m
    exact ⟨a,d,e,b,c⟩
  · intro x y k
    obtain ⟨j,u,v⟩ := h.cover _ _ ((swap_foot _ _ _).mp k)
    exact ⟨j,u,(swap_foot _ _ _).mpr v⟩
  intro i m j n x y k l
  exact h.apart i m j n _ _ ((swap_foot _ _ _).mp k) ((swap_deep _ _ _).mp l)

variable [Finite E]

theorem Floor.east (h : Floor t S p) (m : i ∈ S) (r : (t i).right < p.right) :
    ∃ j ∈ S, j ≠ i ∧ (t j).left = (t i).right := by
  obtain ⟨a,b,_,c,d⟩ := h.fits i m
  let x := (t i).right
  let y := (t i).top + (t i).side/2
  have y0 : (t i).top < y := by dsimp [y]; linarith
  have y1 : y < (t i).bottom := by dsimp [y,Tile.bottom]; linarith
  have x0 : (t i).left < x := lt_add_of_pos_right _ a
  have w : 0 < p.right - x := sub_pos.mpr r
  obtain ⟨⟨j,mj⟩,u,z,v,hz,_⟩ := on_ray
    (S := fun j : S => {z | foot (t j) (x+z) y})
    (fun j => foot_closed _ (by fun_prop) continuous_const) w (by
      intro z l n
      obtain ⟨j,mj,k⟩ := h.cover (x+z) y ⟨by linarith,by linarith,c.trans y0.le,y1.le.trans d⟩
      exact ⟨⟨j,mj⟩,k⟩)
  change foot (t j) (x+0) y at u
  change foot (t j) (x+z) y at v
  rw [add_zero] at u
  have ne : j ≠ i := by
    intro e
    have t' := v.2.1
    rw [e] at t'
    exact (lt_add_of_pos_right _ hz).not_ge t'
  refine ⟨j,mj,ne,le_antisymm u.1 ?_⟩
  by_contra! g
  obtain ⟨q,k,l⟩ := exists_between (max_lt g x0)
  apply ne
  exact h.apart _ mj _ m q y ⟨(max_lt_iff.mp k).1.le,l.le.trans u.2.1,u.2.2⟩
    ⟨(max_lt_iff.mp k).2,l,y0,y1⟩

theorem Floor.left_gap (h : Floor t S p) (m : Lightest t S i) : p.left < (t i).left := by
  obtain ⟨a,b,_,_,_⟩ := h.fits i m.mem
  by_contra! n
  have e := le_antisymm n b
  have c := h.small i m.mem
  obtain ⟨j,u,ne,r⟩ := h.east m.mem (by unfold Tile.right; linarith)
  have f := m.lt j u ne
  obtain ⟨d,_,_,k,l⟩ := h.fits j u
  have inside : (t j).top < (t j).bottom := lt_add_of_pos_right _ d
  obtain ⟨y,y1,y2,o⟩ : ∃ y, (t j).top < y ∧ y < (t j).bottom ∧
      (y < (t i).top ∨ (t i).bottom < y) := by
    rcases lt_or_ge (t j).top (t i).top with s|s
    · obtain ⟨y,h1,h2⟩ := exists_between (lt_min inside s)
      exact ⟨y,h1,(lt_min_iff.mp h2).1,.inl (lt_min_iff.mp h2).2⟩
    have g : (t i).bottom < (t j).bottom := by unfold Tile.bottom; linarith
    obtain ⟨y,h1,h2⟩ := exists_between (max_lt inside g)
    exact ⟨y,(max_lt_iff.mp h1).1,h2,.inr (max_lt_iff.mp h1).2⟩
  obtain ⟨v,w,q⟩ := h.cover p.left y
    ⟨le_rfl,(lt_add_of_pos_right _ h.pos).le,k.trans y1.le,y2.le.trans l⟩
  have vi : v ≠ i := by
    intro t'
    subst v
    rcases o with g|g
    · exact g.not_ge q.2.2.1
    exact g.not_ge q.2.2.2
  have g := m.lt v w vi
  have lv := le_antisymm q.1 (h.fits v w).2.1
  have h1 : (t j).left < (t v).right := by rw [r];unfold Tile.right;linarith
  have h2 : (t j).left < (t j).right := lt_add_of_pos_right _ d
  obtain ⟨x,gx,rx⟩ := exists_between (lt_min h1 h2)
  have le : (t v).left < (t j).left := by rw [r];unfold Tile.right;linarith
  have vj := h.apart v w j u x y ⟨(le.trans gx).le,(lt_min_iff.mp rx).1.le,q.2.2⟩
    ⟨gx,(lt_min_iff.mp rx).2,y1,y2⟩
  exact le.ne (by rw [vj])

theorem Floor.gaps (h : Floor t S p) (m : Lightest t S i) :
    p.left < (t i).left ∧ (t i).right < p.right ∧
    p.top < (t i).top ∧ (t i).bottom < p.bottom := by
  have r := h.mirror_floor.left_gap (i := i) ⟨m.mem,m.lt⟩
  have s := h.swap_floor.mirror_floor.left_gap (i := i) ⟨m.mem,m.lt⟩
  exact ⟨h.left_gap m,lt_of_neg_lt_neg r,h.swap_floor.left_gap ⟨m.mem,m.lt⟩,lt_of_neg_lt_neg s⟩

end
end Xu.Dissection
