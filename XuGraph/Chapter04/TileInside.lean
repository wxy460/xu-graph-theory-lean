import XuGraph.Chapter04.TileCertificate
import XuGraph.Chapter04.TileStrips

namespace Xu.Tiling
open Finset
noncomputable section
open scoped Classical
variable {E : Type*} [Fintype E] {S : Finset E} {l r a b : ℝ}

def Tile.Meets (t : Tile) (l r a b : ℝ) :=
  t.left < r ∧ l < t.right ∧ t.top < b ∧ a < t.bottom

def Intact (t : E → Tile) (l r a b : ℝ) :=
  ∀ u, (t u).Meets l r a b →
    l ≤ (t u).left ∧ (t u).right ≤ r ∧ a ≤ (t u).top ∧ (t u).bottom ≤ b

def BoxTest (t : E → Tile) (W H : ℝ) :=
  ∀ i j, i ≠ j → (t i).right ≤ (t j).right → (t i).bottom ≤ (t j).bottom →
    (t i).left ≤ (t j).left → (t i).top ≤ (t j).top →
    (∃ u, (t u).left = (t i).left ∧ (t u).bottom = (t j).bottom) →
    (∃ v, (t v).right = (t j).right ∧ (t v).top = (t i).top) →
    Intact t (t i).left (t j).right (t i).top (t j).bottom →
    (t i).left = 0 ∧ (t i).top = 0 ∧ (t j).right = W ∧ (t j).bottom = H

namespace Squared
variable (R : Squared E)

theorem intact (t : Tiles R.tile S l r a b) : Intact R.tile l r a b := by
  intro u m
  have f := R.side_pos u
  have i : (R.tile u).left < (R.tile u).right := lt_add_of_pos_right _ f
  have j : (R.tile u).top < (R.tile u).bottom := lt_add_of_pos_right _ f
  obtain ⟨v,⟨p,h⟩,_⟩ := t.unique (le_max_left l (R.tile u).left) (max_lt t.wide m.1)
    (le_max_left a (R.tile u).top) (max_lt t.tall m.2.2.1)
  have e : u = v := R.tiling.disjoint (mem_univ _) (mem_univ _)
    ⟨le_max_right _ _,max_lt m.2.1 i,le_max_right _ _,max_lt m.2.2.2 j⟩ h
  exact (t.fits u (e.symm ▸ p)).2

def contained (l r a b : ℝ) := univ.filter fun u => (R.tile u).Fits l r a b

theorem tiles_of_intact (x : l < r) (y : a < b) (lx : 0 ≤ l) (rx : r ≤ R.width)
    (ay : 0 ≤ a) (byy : b ≤ R.height) (h : Intact R.tile l r a b) :
    Tiles R.tile (R.contained l r a b) l r a b := by
  refine ⟨x,y,fun _ g => (mem_filter.mp g).2,?_⟩
  intro u v
  by_cases k : (l ≤ u ∧ u < r) ∧ (a ≤ v ∧ v < b)
  · obtain ⟨i,⟨_,hi⟩,_⟩ := R.tiling.unique (lx.trans k.1.1) (k.1.2.trans_le rx)
      (ay.trans k.2.1) (k.2.2.trans_le byy)
    have m : (R.tile i).Meets l r a b :=
      ⟨hi.1.trans_lt k.1.2,k.1.1.trans_lt hi.2.1,
        hi.2.2.1.trans_lt k.2.2,k.2.1.trans_lt hi.2.2.2⟩
    have z : i ∈ R.contained l r a b :=
      mem_filter.mpr ⟨mem_univ _,R.side_pos i,h i m⟩
    rw [band_in k.1.1 k.1.2,band_in k.2.1 k.2.2,mul_one]
    exact R.column_one z hi
  have zero : band l r u * band a b v = 0 := by
    rw [band_eq x.le,band_eq y.le]
    split_ifs <;> simp
    tauto
  rw [zero]
  apply R.column_zero
  intro i mi p
  obtain ⟨_,i₁,i₂,i₃,i₄⟩ := (mem_filter.mp mi).2
  exact k ⟨⟨i₁.trans p.1,p.2.1.trans_le i₂⟩,
    ⟨i₃.trans p.2.2.1,p.2.2.2.trans_le i₄⟩⟩

theorem boxes_of_simple (h : R.Simple) : BoxTest R.tile R.width R.height := by
  intro i j d rr bb ll aa _ _ safe
  obtain ⟨ip,il,_,ia,_⟩ := R.tiling.fits i (mem_univ _)
  obtain ⟨jp,_,jr,_,jb⟩ := R.tiling.fits j (mem_univ _)
  let S := R.contained (R.tile i).left (R.tile j).right (R.tile i).top (R.tile j).bottom
  have t : Tiles R.tile S (R.tile i).left (R.tile j).right (R.tile i).top (R.tile j).bottom :=
    R.tiles_of_intact ((show (R.tile i).left < (R.tile i).right from lt_add_of_pos_right _ ip).trans_le rr)
      ((show (R.tile i).top < (R.tile i).bottom from lt_add_of_pos_right _ ip).trans_le bb)
      il jr ia jb safe
  have mi : i ∈ S := mem_filter.mpr ⟨mem_univ _,ip,le_refl _,rr,le_refl _,bb⟩
  have mj : j ∈ S := mem_filter.mpr ⟨mem_univ _,jp,ll,le_refl _,aa,le_refl _⟩
  have k : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨i,mi,j,mj,d⟩
  have e : S = univ := by
    by_contra p
    exact h ⟨S,Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,p⟩,k,_,_,_,_,t⟩
  obtain ⟨u,_,x,y⟩ := R.tiling.corner_tile false false
  obtain ⟨v,_,z,w⟩ := R.tiling.corner_tile true true
  simp only [Bool.false_eq_true,if_false,if_true] at x y z w
  obtain ⟨_,f,_,g,_⟩ := t.fits u (e.symm ▸ mem_univ _)
  obtain ⟨_,_,m,_,n⟩ := t.fits v (e.symm ▸ mem_univ _)
  exact ⟨le_antisymm (f.trans_eq x) il,le_antisymm (g.trans_eq y) ia,
    le_antisymm jr (z ▸ m),le_antisymm jb (w ▸ n)⟩

theorem simple_of_boxes (test : BoxTest R.tile R.width R.height) : R.Simple := by
  rintro ⟨T,p,k,l,r,a,b,v⟩
  obtain ⟨i,mi,c,d⟩ := v.corner_tile false false
  obtain ⟨j,mj,e,f⟩ := v.corner_tile true true
  obtain ⟨u,_,u₁,u₂⟩ := v.corner_tile false true
  obtain ⟨w,_,w₁,w₂⟩ := v.corner_tile true false
  simp only [Bool.false_eq_true,if_false,if_true] at c d e f u₁ u₂ w₁ w₂
  have ne : i ≠ j := by
    rintro rfl
    have z := v.whole_tile mi c e d f
    omega
  obtain ⟨_,_,i₁,_,i₂⟩ := v.fits i mi
  obtain ⟨_,j₁,_,j₂,_⟩ := v.fits j mj
  have t := test i j ne (by rwa [e]) (by rwa [f]) (by rwa [c]) (by rwa [d])
    ⟨u,u₁.trans c.symm,u₂.trans f.symm⟩ ⟨w,w₁.trans e.symm,w₂.trans d.symm⟩
  rw [c,d,e,f] at t
  obtain ⟨rfl,rfl,rfl,rfl⟩ := t (R.intact v)
  exact p.2 (R.tiling.all_of_same v p.1)

theorem simple_iff_boxes : R.Simple ↔ BoxTest R.tile R.width R.height :=
  ⟨R.boxes_of_simple,R.simple_of_boxes⟩

end Squared
end

variable {E : Type*} [Fintype E] (P : E → Piece) (W H : ℕ)

def GridBoxes :=
  ∀ i j, i ≠ j → (P i).r ≤ (P j).r → (P i).b ≤ (P j).b →
    (P i).x ≤ (P j).x → (P i).y ≤ (P j).y →
    (∃ u, (P u).x = (P i).x ∧ (P u).b = (P j).b) →
    (∃ v, (P v).r = (P j).r ∧ (P v).y = (P i).y) →
    (∀ u, ((P u).x < (P j).r ∧ (P i).x < (P u).r ∧ (P u).y < (P j).b ∧ (P i).y < (P u).b) →
      (P i).x ≤ (P u).x ∧ (P u).r ≤ (P j).r ∧ (P i).y ≤ (P u).y ∧ (P u).b ≤ (P j).b) →
    (P i).x = 0 ∧ (P i).y = 0 ∧ (P j).r = W ∧ (P j).b = H

theorem grid_iff_boxes (n : 2 ≤ Fintype.card E) (c : Certificate P W H) :
    (fromGrid P W H n c).Simple ↔ GridBoxes P W H := by
  rw [Squared.simple_iff_boxes]
  simp only [BoxTest,Intact,Tile.Meets,fromGrid,Piece.right,Piece.bottom]
  simp only [GridBoxes,Piece.tile,Nat.cast_le,Nat.cast_lt,Nat.cast_inj,Nat.cast_eq_zero]

end Xu.Tiling
