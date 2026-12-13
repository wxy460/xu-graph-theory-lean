import XuGraph.Chapter04.SquaredRectangle
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Xu.Tiling
open Finset
noncomputable section

def Tile.swap (u : Tile) : Tile := ⟨u.top,u.left,u.side⟩
def Tile.offset (a : ℝ) (u : Tile) : Tile := ⟨a + u.left,u.top,u.side⟩
def Tile.scale (k : ℝ) (u : Tile) : Tile := ⟨k * u.left,k * u.top,k * u.side⟩

theorem Tiles.scale {I : Type*} {t : I → Tile} {S : Finset I} {k w h : ℝ}
    (l : Tiles t S 0 w 0 h) (pos : 0 < k) :
    Tiles (fun i => (t i).scale k) S 0 (k*w) 0 (k*h) := by
  refine ⟨mul_pos pos l.wide,mul_pos pos l.tall,?_,?_⟩
  · intro i mi
    obtain ⟨p,r,s,f,g⟩ := l.fits i mi
    refine ⟨mul_pos pos p,mul_nonneg pos.le r,?_,mul_nonneg pos.le f,?_⟩
    · change k * (t i).left + k * (t i).side ≤ k*w
      rw [← mul_add];exact mul_le_mul_of_nonneg_left s pos.le
    change k * (t i).top + k * (t i).side ≤ k*h
    rw [← mul_add];exact mul_le_mul_of_nonneg_left g pos.le
  intro x y
  have f (a b z : ℝ) : band a b (z/k) = band (k*a) (k*b) z := by
    simp only [band,le_div_iff₀' pos]
  have e := l.cover (x/k) (y/k)
  simp only [Tile.X,Tile.Y,Tile.right,Tile.bottom,f,mul_zero,mul_add] at e
  exact e

def Squared.scale {I : Type*} [Fintype I] (R : Squared I) {k : ℝ} (pos : 0 < k) :
    Squared I :=
  ⟨k * R.width,k * R.height,fun i => (R.tile i).scale k,R.count,R.tiling.scale pos⟩

theorem Squared.Perfect.scale {I : Type*} [Fintype I] {R : Squared I} (p : R.Perfect)
    {k : ℝ} (pos : 0 < k) : (R.scale pos).Perfect :=
  fun _ _ h => p (mul_left_cancel₀ pos.ne' h)

def Paved (w h : ℝ) (A : Set ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Tile), Tiles t univ 0 w 0 h ∧
    Function.Injective (fun i => (t i).side) ∧ ∀ i, (t i).side ∈ A

namespace Paved
variable {w h a b k : ℝ} {A B C : Set ℝ}

theorem mono (p : Paved w h A) (s : A ⊆ B) : Paved w h B := by
  obtain ⟨I,n,t,l,u,m⟩ := p
  exact ⟨I,n,t,l,u,fun i => s (m i)⟩

theorem square (a : 0 < w) : Paved w w {w} := by
  refine ⟨Unit,inferInstance,fun _ => ⟨0,0,w⟩,⟨a,a,fun _ _ => ?_,?_⟩,
    fun _ _ _ => Subsingleton.elim _ _,fun _ => rfl⟩
  · simp [Tile.Fits,Tile.bottom,Tile.right,a]
  intro x y
  simp [Tile.X,Tile.Y,Tile.bottom,Tile.right]

theorem flip (p : Paved w h A) : Paved h w A := by
  obtain ⟨I,n,t,l,u,m⟩ := p
  refine ⟨I,n,fun i => (t i).swap,⟨l.tall,l.wide,fun i mi => ?_,?_⟩,u,m⟩
  · obtain ⟨a,b,c,d,e⟩ := l.fits i mi
    exact ⟨a,d,e,b,c⟩
  exact l.cover.transpose

theorem beside (p : Paved w h A) (q : Paved a h B) (d : ∀ s ∈ A, s ∉ B) :
    Paved (w+a) h (A ∪ B) := by
  obtain ⟨I,n,t,l,u,m⟩ := p
  obtain ⟨J,n',t',l',u',m'⟩ := q
  let f : I ⊕ J → Tile := Sum.elim t (fun i => (t' i).offset w)
  refine ⟨I ⊕ J,inferInstance,f,⟨add_pos l.wide l'.wide,l.tall,?_,?_⟩,?_,?_⟩
  · rintro (i|i) _
    · obtain ⟨b,c,g,j,k⟩ := l.fits i (mem_univ _)
      exact ⟨b,c,g.trans (le_add_of_nonneg_right l'.wide.le),j,k⟩
    obtain ⟨b,c,g,j,k⟩ := l'.fits i (mem_univ _)
    exact ⟨b,add_nonneg l.wide.le c,by
      change w + (t' i).left + (t' i).side ≤ w + a
      rw [add_assoc]; exact add_le_add_right g _,j,k⟩
  · intro x y
    have step (i : J) : ((t' i).offset w).X x = (t' i).X (x-w) := by
      simp only [Tile.X,Tile.right,Tile.offset,band,add_assoc,le_sub_iff_add_le']
      split_ifs <;> rfl
    have shift : band 0 a (x-w) = band w (w+a) x := by
      simp only [band,le_sub_iff_add_le',add_zero]
    rw [Fintype.sum_sum_type]
    simp only [f,Sum.elim_inl,Sum.elim_inr,step]
    change (∑ i, (t i).X x * (t i).Y y) + ∑ j, (t' j).X (x-w) * (t' j).Y y = _
    rw [l.cover,l'.cover,shift]
    unfold band
    ring
  · rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (u e)
    · exact (d _ (m i) ((show (t' j).side = (t i).side from e.symm) ▸ m' j)).elim
    · exact (d _ (m j) ((show (t' i).side = (t j).side from e) ▸ m' i)).elim
    exact congrArg Sum.inr (u' e)
  rintro (i|i)
  · exact Or.inl (m i)
  exact Or.inr (m' i)

theorem above (p : Paved w h A) (q : Paved w a B) (d : ∀ s ∈ A, s ∉ B) :
    Paved w (h+a) (A ∪ B) := (p.flip.beside q.flip d).flip

theorem scale (p : Paved w h A) (pos : 0 < k) :
    Paved (k*w) (k*h) ((k * ·) '' A) := by
  obtain ⟨I,n,t,l,u,m⟩ := p
  exact ⟨I,n,fun i => (t i).scale k,l.scale pos,
    fun _ _ a => u (mul_left_cancel₀ pos.ne' a),fun i => ⟨_,m i,rfl⟩⟩

theorem of_squared {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect)
    (s : ∀ i, (R.tile i).side ∈ A) : Paved R.width R.height A :=
  ⟨I,inferInstance,R.tile,R.tiling,p,s⟩

theorem finite_support (p : Paved w h A) : ∃ U : Set ℝ, U.Finite ∧ U ⊆ A ∧ Paved w h U := by
  obtain ⟨I,n,t,l,u,m⟩ := p
  exact ⟨Set.range (fun i => (t i).side),Set.finite_range _,Set.range_subset_iff.mpr m,
    I,n,t,l,u,fun i => ⟨i,rfl⟩⟩

theorem squared (p : Paved w h A) (d : w ∉ A) :
    ∃ (I : Type) (_ : Fintype I) (R : Squared I), R.width = w ∧ R.height = h ∧ R.Perfect := by
  obtain ⟨I,n,t,l,u,m⟩ := p
  have k := l.cover.horizontal 0
  rw [band_in le_rfl l.tall,one_mul,sub_zero] at k
  have many : 2 ≤ Fintype.card I := by
    by_contra! one
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (k.trans_ne l.wide.ne')
    have sm : #(@univ I n) = 1 := by
      have b := card_pos.mpr (show (@univ I n).Nonempty from ⟨i,mem_univ _⟩)
      rw [card_univ] at b ⊢
      omega
    have eq : (univ : Finset I) = {i} := (eq_of_subset_of_card_le (subset_univ {i})
      (by rw [sm,card_singleton])).symm
    rw [eq,sum_singleton] at k
    have b := l.fits i (mem_univ _)
    rw [Tile.Y,Tile.bottom,band_eq (le_add_of_nonneg_right b.1.le)] at k
    split at k
    · rw [one_mul] at k
      exact d (k ▸ m i)
    rw [zero_mul] at k
    exact l.wide.ne k
  exact ⟨I,n,⟨w,h,t,many,l⟩,rfl,rfl,u⟩

end Paved
end
end Xu.Tiling
