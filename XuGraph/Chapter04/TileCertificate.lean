import XuGraph.Chapter04.TileCorners

namespace Xu.Tiling
open Finset

structure Piece where
  x : ℕ
  y : ℕ
  s : ℕ
  deriving Repr, DecidableEq

def Piece.r (t : Piece) := t.x + t.s
def Piece.b (t : Piece) := t.y + t.s

def Piece.tile (t : Piece) : Tile := ⟨t.x,t.y,t.s⟩

theorem Piece.right (t : Piece) : t.tile.right = (t.r : ℝ) := by
  simp [tile,r,Tile.right]

theorem Piece.bottom (t : Piece) : t.tile.bottom = (t.b : ℝ) := by
  simp [tile,b,Tile.bottom]

def delta (u v z : ℕ) : ℤ := (if u = z then 1 else 0) - (if v = z then 1 else 0)

theorem delta_cast (u v z : ℕ) : jump u v z = (delta u v z : ℝ) := by
  simp [jump,delta,apply_ite ((↑) : ℤ → ℝ)]

variable {E : Type*} [Fintype E] (P : E → Piece) (W H : ℕ)

def CheckAt (x y : ℕ) :=
  ∑ i, delta (P i).x (P i).r x * delta (P i).y (P i).b y = delta 0 W x * delta 0 H y

def Certificate := (0 < W ∧ 0 < H) ∧
    (∀ i, 0 < (P i).s ∧ (P i).r ≤ W ∧ (P i).b ≤ H) ∧
    (∀ x y : Bool, CheckAt P W H (if x then W else 0) (if y then H else 0)) ∧
    ∀ i, ∀ x y : Bool, CheckAt P W H (if x then (P i).r else (P i).x)
      (if y then (P i).b else (P i).y)

theorem CheckAt.real {x y : ℕ} (h : CheckAt P W H x y) :
    ∑ i, jump (P i).tile.left (P i).tile.right x * jump (P i).tile.top (P i).tile.bottom y =
      jump 0 W x * jump 0 H y := by
  simp only [Piece.right,Piece.bottom]
  rw [← Nat.cast_zero (R := ℝ)]
  change ∑ i, jump (P i).x (P i).r x * jump (P i).y (P i).b y =
    jump (↑(0 : ℕ)) W x * jump (↑(0 : ℕ)) H y
  simp only [delta_cast]
  unfold CheckAt at h
  exact_mod_cast h

theorem certified (c : Certificate P W H) : Tiles (fun i => (P i).tile) univ 0 W 0 H := by
  refine ⟨Nat.cast_pos.mpr c.1.1,Nat.cast_pos.mpr c.1.2,fun i _ => ?_,of_corners ?_⟩
  · simp only [Tile.Fits,Piece.right,Piece.bottom]
    obtain ⟨p,q,k⟩ := c.2.1 i
    exact ⟨Nat.cast_pos.mpr p,Nat.cast_nonneg _,Nat.cast_le.mpr q,Nat.cast_nonneg _,Nat.cast_le.mpr k⟩
  intro x y
  by_cases m : ∃ i, jump (P i).tile.left (P i).tile.right x *
      jump (P i).tile.top (P i).tile.bottom y ≠ 0
  · obtain ⟨i,t⟩ := m
    obtain ⟨h,k⟩ := mul_ne_zero_iff.mp t
    have e : ∃ z : Bool, ((if z then (P i).r else (P i).x : ℕ) : ℝ) = x := by
      rcases jump_ends h with a|a
      · exact ⟨false,a⟩
      exact ⟨true,((P i).right).symm.trans a⟩
    have f : ∃ z : Bool, ((if z then (P i).b else (P i).y : ℕ) : ℝ) = y := by
      rcases jump_ends k with a|a
      · exact ⟨false,a⟩
      exact ⟨true,((P i).bottom).symm.trans a⟩
    obtain ⟨u,rfl⟩ := e
    obtain ⟨v,rfl⟩ := f
    exact CheckAt.real _ _ _ (c.2.2.2 i u v)
  push Not at m
  have z := sum_eq_zero (s := univ) (fun i _ => m i)
  by_cases n : jump 0 W x * jump 0 H y = 0
  · exact z.trans n.symm
  obtain ⟨h,k⟩ := mul_ne_zero_iff.mp n
  rcases jump_ends h with rfl|rfl <;> rcases jump_ends k with rfl|rfl
  · simpa using CheckAt.real _ _ _ (c.2.2.1 false false)
  · simpa using CheckAt.real _ _ _ (c.2.2.1 false true)
  · simpa using CheckAt.real _ _ _ (c.2.2.1 true false)
  exact CheckAt.real _ _ _ (c.2.2.1 true true)

def fromGrid (n : 2 ≤ Fintype.card E) (c : Certificate P W H) : Squared E :=
  ⟨W,H,fun i => (P i).tile,n,certified P W H c⟩

def DistinctSizes := ∀ i j, (P i).s = (P j).s → i = j

def CornerTest :=
  ∀ i j, i ≠ j → (P i).r ≤ (P j).r → (P i).b ≤ (P j).b →
    (P i).x ≤ (P j).x → (P i).y ≤ (P j).y →
    (∃ u, (P u).x = (P i).x ∧ (P u).b = (P j).b) →
    (∃ v, (P v).r = (P j).r ∧ (P v).y = (P i).y) →
    (P i).x = 0 ∧ (P i).y = 0 ∧ (P j).r = W ∧ (P j).b = H

theorem grid_simple (n : 2 ≤ Fintype.card E) (c : Certificate P W H) (k : CornerTest P W H) :
    (fromGrid P W H n c).Simple := by
  apply Squared.simple_of_corners
  simp only [NoInnerCorners,fromGrid,Piece.right,Piece.bottom]
  simpa only [CornerTest,Piece.tile,Nat.cast_le,Nat.cast_inj,Nat.cast_eq_zero] using k

theorem grid_perfect (n : 2 ≤ Fintype.card E) (c : Certificate P W H) (k : DistinctSizes P) :
    (fromGrid P W H n c).Perfect := fun i j a => k i j (Nat.cast_injective (R := ℝ) a)

end Xu.Tiling
