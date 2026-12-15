import XuGraph.Chapter04.AxisDisplay

namespace Xu.Tiling.LevelSearch.AxisIndex
open Finset
variable {a b : Bands} {i j k m n c d : ℕ}


variable {R : Squared (Fin n)} {u v : ℝ}

theorem translate (t : ℝ) (r : Bool) (p h : ℕ) (q s : ℤ) (x y : ℝ) (l : 0 < t)
    (w : (p : ℤ) = if r then (h : ℤ)-q-s else q) (e : x = t*q) (a : y = t*s) :
    (p : ℝ) = Axis.start h t⁻¹ r x (x+y) := by
  rw [e,a]
  cases r with
  | false =>
    simp only [Bool.false_eq_true,if_false] at w
    simp only [Axis.start,Bool.false_eq_true,if_false,inv_mul_cancel_left₀ l.ne']
    exact_mod_cast w
  | true =>
    simp only [if_true] at w
    simp only [Axis.start,if_true,← mul_add,inv_mul_cancel_left₀ l.ne',← sub_sub]
    exact_mod_cast w

theorem find_reverse {p : Bool} (q : fits n c p a) :
    ∃ f, ∀ z ∈ a.intervals, agrees n c p f z := by
  simp only [fits,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true] at q
  exact q.2.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem describe (p : R.Perfect) (h : R.Projection a u) (k : R.swap.Projection b v)
    (x : fits n c true a) (y : fits n c false b) : (row n c).Named R := by
  obtain ⟨ud,bt⟩ := find_reverse x
  obtain ⟨lr,al⟩ := find_reverse y
  simp only [fits,Bool.and_eq_true,beq_iff_eq,if_true,Bool.false_eq_true,if_false] at x y
  have scale := h.same_scale k (x.1.1.symm.trans y.1.2)
  subst v
  have w : ((row n c).width : ℝ) = u⁻¹ * R.width := by
    rw [h.wide,inv_mul_cancel_left₀ h.positive.ne']
    exact_mod_cast x.1.1
  have z : ((row n c).height : ℝ) = u⁻¹ * R.height := by
    rw [h.high,inv_mul_cancel_left₀ h.positive.ne']
    exact_mod_cast x.1.2
  let B := row n c
  have place (i : Fin n) : ∃ j,
      (B.piece j).tile.side = u⁻¹*(R.tile i).side ∧
      (B.piece j).tile.left = Axis.start B.width u⁻¹ lr (R.tile i).left (R.tile i).right ∧
      (B.piece j).tile.top = Axis.start B.height u⁻¹ ud (R.tile i).top (R.tile i).bottom := by
    obtain ⟨f,r,fy,fs⟩ := h.forward i
    obtain ⟨g,s,gx,gs⟩ := k.forward i
    change (R.tile i).side = u * g.2 at gs
    have eq : f.2 = g.2 := by exact_mod_cast mul_left_cancel₀ h.positive.ne' (fs.symm.trans gs)
    have a₁ := bt f r
    have a₂ := al g s
    simp only [agrees,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
      if_true,Bool.false_eq_true,if_false] at a₁ a₂
    rw [← eq] at a₂ gs
    refine ⟨⟨_,a₁.1.1⟩,?_,?_,?_⟩
    · rw [fs,inv_mul_cancel_left₀ h.positive.ne']
      change ((sample c (fetch c f.2.toNat)).s : ℝ) = _
      exact_mod_cast a₁.1.2
    · exact translate u lr _ _ _ _ _ _ h.positive a₂.2 gx gs
    exact translate u ud _ _ _ _ _ _ h.positive a₁.2 fy fs
  choose f hf using place
  have iv : Function.Injective f := by
    intro i j h₀
    apply p
    apply mul_left_cancel₀ (inv_pos.mpr h.positive).ne'
    exact (hf i).1.symm.trans ((congrArg (fun y => (B.piece y).tile.side) h₀).trans (hf j).1)
  exact ⟨u⁻¹,lr,ud,Equiv.ofBijective f (Finite.injective_iff_bijective.mp iv),
    ⟨inv_pos.mpr h.positive,w,z,fun i => (hf i).1,fun i => (hf i).2.1,fun i => (hf i).2.2⟩⟩

end Xu.Tiling.LevelSearch.AxisIndex
