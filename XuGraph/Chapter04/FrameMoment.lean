import XuGraph.Chapter04.PackedGallery
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Real.Archimedean

namespace Xu.Tiling
open Finset
namespace Frame
variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

noncomputable section
def term (w h : ℝ) (t : Tile) :=
  t.side * ((2*t.left+t.side-w)^2 + (2*t.top+t.side-h)^2)

def moment (R : Squared I) := ∑ i, term R.width R.height (R.tile i)

theorem term_swap (w h : ℝ) (t : Tile) : term h w t.swap = term w h t := by
  simp only [term,Tile.swap]
  ring

theorem term_scale {s t : Tile} {w h k : ℝ} (lr ud : Bool)
    (a : t.side = k*s.side)
    (x : t.left = if lr then k*w-k*s.right else k*s.left)
    (y : t.top = if ud then k*h-k*s.bottom else k*s.top) :
    term (k*w) (k*h) t = k^3 * term w h s := by
  cases lr <;> cases ud <;>
    simp only [term,a,x,y,Tile.right,Tile.bottom,Bool.false_eq_true,if_true,if_false] <;> ring

theorem moment_similar {R : Squared I} {S : Squared J} (sim : R.Similar S) :
    moment S * (R.width + R.height)^3 = moment R * (S.width + S.height)^3 := by
  obtain ⟨k,sw,lr,ud,e,_,a,b,q⟩ := sim
  have c : moment S = k^3 * moment R := by
    rw [moment,moment,mul_sum,← Equiv.sum_comp e]
    refine sum_congr rfl fun j _ => ?_
    obtain ⟨s,x,y⟩ := q j
    rw [a] at x ⊢
    rw [b] at y ⊢
    rw [term_scale lr ud s x y]
    split <;> simp [term_swap]
  rw [c,a,b]
  cases sw <;> simp only [if_true,if_false,Bool.false_eq_true] <;> ring

def index (R : Squared I) : ℕ := ⌊10^24 * moment R / (R.width + R.height)^3⌋₊

theorem index_similar {R : Squared I} {S : Squared J} (sim : R.Similar S) :
    index R = index S := by
  have pos (A : Type) [Fintype A] (Q : Squared A) : 0 < (Q.width + Q.height)^3 :=
    pow_pos (add_pos Q.tiling.wide Q.tiling.tall) 3
  unfold index
  congr 1
  apply (div_eq_div_iff (pos I R).ne' (pos J S).ne').mpr
  rw [mul_assoc,mul_assoc, moment_similar sim]

end

def part (w h : ℕ) (p : Piece) :=
  p.s * (Packed.arm (2*p.x+p.s) w + Packed.arm (2*p.y+p.s) h)

def code (P : Template n) :=
  10^24 * (∑ j, part P.width P.height (P.piece j)) / (P.width+P.height)^3

theorem part_cast (w h : ℕ) (p : Piece) :
    (part w h p : ℝ) = term w h p.tile := by
  simp only [part,Nat.cast_mul,Nat.cast_add,Packed.arm_cast,Nat.cast_ofNat,term,Piece.tile]

def Valid (P : Template n) := Certificate P.piece P.width P.height ∧ DistinctSizes P.piece

noncomputable def figure (P : Template n) (h : Valid P) (k : 2 ≤ n) : Squared (Fin n) :=
  fromGrid P.piece P.width P.height (by simpa using k) h.1

theorem figure_perfect (P : Template n) (h : Valid P) (k : 2 ≤ n) :
    (figure P h k).Perfect :=
  grid_perfect _ _ _ _ _ h.2

theorem code_index (P : Template n) (h : Valid P) (k : 2 ≤ n) :
    code P = index (figure P h k) := by
  have a : ((∑ j, part P.width P.height (P.piece j) : ℕ) : ℝ) = moment (figure P h k) := by
    rw [moment,Nat.cast_sum]
    exact sum_congr rfl fun j _ => part_cast _ _ _
  rw [index,← a]
  change _ = ⌊(10:ℝ)^24 * _ / ((P.width:ℝ) + (P.height:ℝ))^3⌋₊
  rw [code,← Nat.floor_div_eq_div (K := ℝ)]
  norm_num [Nat.cast_sum]

theorem cardinal_lower {m b : ℕ} {P : Squared (Fin n) → Prop} {T : Fin m → Template n}
    (h : ∀ j, Valid (T j)) (k : 2 ≤ n) (inj : Function.Injective (code ∘ T))
    (good : ∀ j, P (figure (T j) (h j) k)) (count : Squared.Count n b P) : m ≤ b := by
  obtain ⟨g,_,_,c⟩ := count
  choose z r using fun j => c _ (good j)
  have u : Function.Injective z := by
    intro i j d
    apply inj
    simp only [Function.comp_apply]
    rw [code_index (T i) (h i) k,code_index (T j) (h j) k,
      index_similar (r i),index_similar (r j),d]
  simpa using Fintype.card_le_of_injective z u

end Frame
end Xu.Tiling
