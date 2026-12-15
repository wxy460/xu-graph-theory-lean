import XuGraph.Chapter04.FirstFour

namespace Xu.Tiling
open Finset
noncomputable section
variable {I : Type} [Fintype I] {R : Squared I} {S : Finset I} {l r a b : ℝ}

def Tile.relative (t : Tile) (l a : ℝ) : Tile := ⟨t.left - l, t.top - a, t.side⟩

theorem band_translate (u v x d : ℝ) : band (u-d) (v-d) x = band u v (x+d) := by
  simp only [band, sub_le_iff_le_add]

omit [Fintype I] in
theorem Tiles.relative {f : I → Tile} (t : Tiles f S l r a b) :
    Tiles (fun i : S => (f i).relative l a) univ 0 (r-l) 0 (b-a) := by
  refine ⟨sub_pos.mpr t.wide,sub_pos.mpr t.tall,?_,?_⟩
  · intro i _
    obtain ⟨p,x,u,y,v⟩ := t.fits i i.property
    simp only [Tile.Fits, Tile.relative, Tile.right, Tile.bottom] at *
    exact ⟨p,sub_nonneg.mpr x,by linarith,sub_nonneg.mpr y,by linarith⟩
  · intro x y
    have h := t.cover (x+l) (y+a)
    rw [← band_translate, ← band_translate,sub_self,sub_self,← Finset.sum_attach] at h
    change ∑ i ∈ S.attach, _ = _
    refine Eq.trans (sum_congr rfl ?_) h
    intro i _
    simp only [Tile.X,Tile.Y,Tile.right,Tile.bottom,Tile.relative]
    rw [sub_add_eq_add_sub,sub_add_eq_add_sub,band_translate,band_translate]

def Squared.sectionAt (R : Squared I) (t : Tiles R.tile S l r a b) (two : 2 ≤ #S) :
    Squared S where
  width := r-l
  height := b-a
  tile i := (R.tile i).relative l a
  count := by simpa using two
  tiling := t.relative

theorem Squared.perfect_section (p : R.Perfect) (t : Tiles R.tile S l r a b) (two : 2 ≤ #S) :
    (R.sectionAt t two).Perfect := by
  intro i j e
  exact Subtype.ext (p e)

def Squared.SquarePart (R : Squared I) :=
  ∃ S : Finset I, S ⊂ univ ∧ 2 ≤ #S ∧ ∃ l r a b,
    Tiles R.tile S l r a b ∧ r-l = b-a

theorem Squared.SquarePart.compound (s : R.SquarePart) : R.Compound := by
  obtain ⟨U,u,k,x,y,v,w,t,_⟩ := s
  exact ⟨U,u,k,x,y,v,w,t⟩

theorem Squared.compound_size (p : R.Perfect) (s : R.Compound) : 10 ≤ R.order := by
  obtain ⟨U,u,k,x,y,v,w,t⟩ := s
  have i := Squared.nine (R := R.sectionAt t k) (Squared.perfect_section p t k)
  have j := card_lt_card u
  simp only [Squared.order,Fintype.card_coe,card_univ] at i j ⊢
  omega

theorem Squared.squarePart_size (p : R.Perfect) (s : R.SquarePart) : 14 ≤ R.order := by
  obtain ⟨U,u,k,x,y,v,w,t,e⟩ := s
  have i := Squared.thirteen (R := R.sectionAt t k) e (Squared.perfect_section p t k)
  have j := card_lt_card u
  simp only [Squared.order,Fintype.card_coe,card_univ] at i j ⊢
  omega

end
end Xu.Tiling
