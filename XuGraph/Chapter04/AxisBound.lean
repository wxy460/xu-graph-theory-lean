import XuGraph.Chapter04.AxisFits
import XuGraph.Chapter04.FrameBatch

namespace Xu.Tiling.LevelSearch.AxisIndex
open Finset
variable {a b : Bands} {i j k m n c d : ℕ}

open Squared Reduced
variable {R S : Squared (Fin n)} {d₀ : ℝ} {I : Index}

theorem boxes {T : Template n} (v : T.Named R) (h : R.Simple) :
    GridBoxes T.piece T.width T.height := by
  obtain ⟨k,l,r,e,w⟩ := v
  have s := w.asFigure.simple_iff_boxes.mp (w.matched.simple_iff.mp h)
  simp only [BoxTest,Intact,Tile.Meets,Template.Displays.asFigure,Piece.right,Piece.bottom] at s
  simp only [Piece.tile,Nat.cast_le,Nat.cast_lt,Nat.cast_inj,Nat.cast_eq_zero] at s
  exact s

def Cleared (I : Index) (n k m : ℕ) :=
  ∀ i, k ≤ i → i < m → ¬ GridBoxes (row n (I.codes i)).piece (row n (I.codes i)).width
    (row n (I.codes i)).height

def Full (I : Index) (n m : ℕ) := ∀ j, 0 < j → 3*(j-1)+4 ≤ 2*n → Enough (allow n m I) n j

theorem projected (l : 3 ≤ n) (h : Full I n m) (p : R.Perfect) (s : R.Simple) :
    ∃ b, allow n m I b ∧ ∃ d, R.Projection b d :=
  R.reduced_levels p (by simp [order]) (side_lt_of_simple s (by simpa [order] using l))
    (side_lt_of_simple (R := R.swap) (R.swap_simple s) (by simpa [order] using l))
    (fun j u v _ => h j u v)

theorem from_axis (h : R.Projection a d₀) :
    positive a ∧ (R.height ≤ R.width → a.height ≤ a.width) ∧
      (R.width ≤ R.height → a.width ≤ a.height) := by
  have w := R.tiling.wide
  have z := R.tiling.tall
  rw [h.wide] at w
  rw [h.high] at z
  rw [h.wide,h.high]
  simp only [positive,mul_pos_iff_of_pos_left h.positive,
    mul_le_mul_iff_right₀ h.positive,Int.cast_pos,Int.cast_le] at *
  exact ⟨⟨w,z⟩,id,id⟩

theorem assigned (l : 3 ≤ n) (h : Full I n m) (t : Cleared I n k m)
    (p : R.Perfect) (s : R.Simple) (wide : R.height ≤ R.width) :
    ∃ i : Fin k, (row n (I.codes i)).Named R := by
  obtain ⟨a,x,u,g⟩ := projected l h p s
  obtain ⟨b,y,v,f⟩ := projected (R := R.swap) l h p (R.swap_simple s)
  obtain ⟨i,a₁,a₂⟩ := select (from_axis g).1 (from_axis f).1 (g.compatible f)
    (f.compatible (R := R.swap) g) ((from_axis g).2.1 wide) ((from_axis f).2.2 wide) x y
  have r := describe p g f a₁ a₂
  have z : i.val < k := lt_of_not_ge fun e => t i e i.isLt (boxes r s)
  exact ⟨⟨i,z⟩,r⟩

def NamedEither (T : Template n) (R : Squared (Fin n)) := T.Named R ∨ T.Named R.swap

theorem switch (R : Squared (Fin n)) : R.Similar R.swap := by
  refine ⟨1,true,false,false,Equiv.refl _,by norm_num,?_,?_,?_⟩ <;> simp [Squared.swap,Tile.swap]

theorem agree {T : Template n} (p : NamedEither T R) (q : NamedEither T S) : R.Similar S := by
  rcases p with a|a <;> rcases q with b|b
  · exact a.similar b
  · exact (a.similar b).trans (switch S).symm
  · exact (switch R).trans (a.similar b)
  exact (switch R).trans ((a.similar b).trans (switch S).symm)

theorem classify (l : 3 ≤ n) (h : Full I n m) (t : Cleared I n k m)
    (p : R.Perfect) (s : R.Simple) : ∃ i : Fin k, NamedEither (row n (I.codes i)) R := by
  rcases le_total R.height R.width with g|g
  · obtain ⟨i,e⟩ := assigned l h t p s g
    exact ⟨i,.inl e⟩
  obtain ⟨i,e⟩ := assigned (R := R.swap) l h t p (R.swap_simple s) g
  exact ⟨i,.inr e⟩

theorem exact_count (l : 3 ≤ n) (h : Full I n m) (t : Cleared I n k m) (b : Frame.AtLeast n k) :
    Squared.Count n k (fun R => R.Perfect ∧ R.Simple) := by
  obtain ⟨f,g,v⟩ := b
  choose j hj using fun i => classify l h t (g i).1 (g i).2.1
  have ij : Function.Injective j := by
    intro x y z
    apply v
    have a := hj x
    rw [z] at a
    exact agree a (hj y)
  refine ⟨f,fun i => ⟨(g i).1,(g i).2.1⟩,v,?_⟩
  rintro R ⟨p,s⟩
  obtain ⟨i,u⟩ := classify l h t p s
  obtain ⟨y,rfl⟩ := Finite.surjective_of_injective ij i
  exact ⟨y,agree u (hj y)⟩

end Xu.Tiling.LevelSearch.AxisIndex
