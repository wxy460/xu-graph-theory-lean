import XuGraph.Chapter04.TileTemplate

namespace Xu.Tiling
open Finset LevelSearch
namespace Template
variable {n m : ℕ} {a b : Bands} {d e : ℝ} {I : Type} [Fintype I] {R : Squared I}
variable {P : Template n} {f : Motion}

theorem restored (h : R.Projection a d) (g : R.swap.Projection b e)
    (c : P.covers f a b) : ∀ i, ∃ j, refineAt f P d (R.tile i) j := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,
    List.any_eq_true] at c
  obtain ⟨⟨⟨l,_⟩,_⟩,t⟩ := c
  obtain rfl := h.same_scale g l
  intro i
  obtain ⟨u,r,y,s⟩ := h.forward i
  obtain ⟨v,q,x,w⟩ := g.forward i
  have eq : u.2 = v.2 := by
    have sw : d * (u.2 : ℝ) = d * v.2 := s.symm.trans w
    exact_mod_cast mul_left_cancel₀ h.positive.ne' sw
  obtain ⟨j,_,z⟩ := (t u r v q).resolve_left (not_not.mpr eq)
  exact ⟨j,placed z h.positive x y s⟩

theorem refine_side {t : Tile} {i : Fin n} (p : refineAt f P d t i) :
    (P.piece i).tile.side = d⁻¹ * t.side := by
  simpa only [apply_ite Tile.side,Tile.swap,ite_self] using p.1

theorem reindex (p : R.Perfect) (sz : R.order = n) (h : R.Projection a d)
    (g : R.swap.Projection b e) (c : P.covers f a b) :
    ∃ z : I ≃ Fin n, ∀ i, refineAt f P d (R.tile i) (z i) := by
  choose z w using restored h g c
  have injective : Function.Injective z := by
    intro i j k
    apply p
    apply mul_left_cancel₀ (inv_ne_zero h.positive.ne')
    rw [← refine_side (w i),← refine_side (w j),k]
  have top := (Fintype.bijective_iff_injective_and_card z).mpr
    ⟨injective,by rw [Fintype.card_fin];exact sz⟩
  exact ⟨Equiv.ofBijective z top,w⟩

theorem similar (p : R.Perfect) (sz : R.order = n) (h : R.Projection a d)
    (g : R.swap.Projection b e) (c : P.covers f a b) (t : P.Good) (k : 2 ≤ n) :
    R.Similar (P.rectangle t k) := by
  obtain ⟨z,w⟩ := reindex p sz h g c
  simp only [covers,Bool.and_eq_true,beq_iff_eq] at c
  have s := congrArg (Int.cast (R := ℝ)) c.1.1.2
  have r := congrArg (Int.cast (R := ℝ)) c.1.2
  refine ⟨d⁻¹,f.swap,f.lr,f.ud,z,inv_pos.mpr h.positive,?_,?_,w⟩
  · change (P.width : ℝ) = _
    simpa only [Int.cast_natCast,Int.cast_ite,h.wide,h.high,mul_ite,inv_mul_cancel_left₀
      h.positive.ne'] using s
  change (P.height : ℝ) = _
  simpa only [Int.cast_natCast,Int.cast_ite,h.wide,h.high,mul_ite,inv_mul_cancel_left₀
    h.positive.ne'] using r

end Template

end Xu.Tiling
