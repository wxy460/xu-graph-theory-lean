import XuGraph.Chapter01.LineObstructions
import XuGraph.Chapter03.Straight
import XuGraph.Chapter03.PlanarBounds

namespace Xu.UnitDistances
open Set unitInterval UGraph
noncomputable section
variable {V : Type*} {P : V → ℂ}

def contacts (P : V → ℂ) : SimpleGraph V where
  Adj x y := dist (P x) (P y) = 1
  symm x y h := (dist_comm _ _).trans h
  loopless := ⟨by simp⟩

theorem interpolation (a b z : ℂ) (t : I) :
    dist (Path.segment a b t) z ^ 2 =
    (1-(t : ℝ)) * dist a z ^ 2 + (t : ℝ) * dist b z ^ 2 -
    (t : ℝ)*(1-(t : ℝ)) * dist a b ^ 2 := by
  rw [Path.segment_apply,AffineMap.lineMap_apply_module]
  have rr (r : ℝ) (w : ℂ) : (r • w).re = r * w.re := Complex.reCLM.map_smul r w
  have ii (r : ℝ) (w : ℂ) : (r • w).im = r * w.im := Complex.imCLM.map_smul r w
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im]
  erw [rr,rr,ii,ii]
  ring

theorem ends {a b : ℂ} (d : dist a b = 1) (t : I) :
    dist (Path.segment a b t) a ^ 2 = (t : ℝ)^2 ∧
    dist (Path.segment a b t) b ^ 2 = (1-(t : ℝ))^2 := by
  rw [interpolation,interpolation,dist_self,dist_self,dist_comm b a,d]
  constructor <;> ring

def Apart (P : V → ℂ) := ∀ x y, x ≠ y → 1 ≤ dist (P x) (P y)

theorem farther (h : Apart P) {a b z w : V} (ua : dist (P a) (P b) = 1)
    (x : z ≠ a) (y : z ≠ b) (m : w = a ∨ w = b) {t : I} (u : t ∈ Ioo (0 : I) 1) :
    dist (Path.segment (P a) (P b) t) (P w) ^ 2 < dist (Path.segment (P a) (P b) t) (P z) ^ 2 := by
  have p : 0 < (t : ℝ) := u.1
  have q : 0 < 1-(t : ℝ) := sub_pos.mpr u.2
  have r := mul_le_mul_of_nonneg_left (show 1 ≤ dist (P a) (P z)^2 by
    nlinarith [h a z x.symm]) q.le
  have l := mul_le_mul_of_nonneg_left (show 1 ≤ dist (P b) (P z)^2 by
    nlinarith [h b z y.symm]) p.le
  rw [interpolation _ _ (P z),ua]
  rcases m with rfl|rfl
  · rw [(ends ua t).1];linarith
  rw [(ends ua t).2];linarith

theorem distinct {a b c d : V} (ab : a ≠ b) (ne : s(a,b) ≠ s(c,d)) :
    ∃ z, z ≠ c ∧ z ≠ d ∧ (z = a ∨ z = b) := by
  rw [Ne,Sym2.eq_iff] at ne
  by_cases h : a ≠ c ∧ a ≠ d
  · exact ⟨a,h.1,h.2,.inl rfl⟩
  exact ⟨b,by grind,by grind,.inr rfl⟩

theorem straight [Nonempty V] (h : Apart P) : (asGraph (contacts P)).StraightPlanar := by
  let G := asGraph (contacts P)
  let f (e : (contacts P).edgeSet) := (G.ends e).out.1
  let l (e : (contacts P).edgeSet) := (G.ends e).out.2
  have k (e) : s(f e,l e) = G.ends e := (G.ends e).out_eq
  have d (e) : dist (P (f e)) (P (l e)) = 1 :=
    (asGraph_adj (contacts P) _ _).mp ⟨e,(k e).symm⟩
  have ne (e) : f e ≠ l e := fun r => by simpa [r] using d e
  have pi : Function.Injective P := by
    intro x y e
    by_contra n
    have := h x y n
    norm_num [e] at this
  let Q : V ↪ ℂ := ⟨P,pi⟩
  have av (e t) (u : t ∈ Ioo (0 : I) 1) (v : V) :
      Path.segment (Q (f e)) (Q (l e)) t ≠ Q v := by
    intro eq
    have r : v ≠ f e := by
      rintro rfl
      exact u.1.ne' (segment_inj (Q.injective.ne (ne e)) (eq.trans (Path.segment _ _).source.symm))
    have b := (ends (d e) t).1
    change Path.segment (P (f e)) (P (l e)) t = P v at eq
    rw [eq] at b
    have hi : (t : ℝ) < 1 := u.2
    nlinarith [h v _ r,t.2.1]
  have meet (e a) (n : e ≠ a) (t : I) (p : t ∈ Ioo (0 : I) 1)
      (u : I) (q : u ∈ Ioo (0 : I) 1) :
      Path.segment (Q (f e)) (Q (l e)) t ≠ Path.segment (Q (f a)) (Q (l a)) u := by
    have b : s(f e,l e) ≠ s(f a,l a) := by
      rw [k,k];exact (asGraph_simple (contacts P)).2.ne n
    obtain ⟨x,r,s,i⟩ := distinct (ne e) b
    obtain ⟨y,w,z,j⟩ := distinct (ne a) b.symm
    intro eq
    have m := farther h (d e) w z i p
    change Path.segment (P (f e)) (P (l e)) t = Path.segment (P (f a)) (P (l a)) u at eq
    rw [eq] at m
    exact (farther h (d a) r s j q).not_ge m.le
  exact ⟨segmentMap G Q f l k ne av meet,fun _ => rfl⟩

open scoped Classical in
theorem bound [Fintype V] (n : 3 ≤ Fintype.card V) (h : Apart P) :
    (contacts P).edgeSet.ncard + 6 ≤ 3 * Fintype.card V := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  letI := Fintype.ofFinite (contacts P).edgeSet
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact (straight h).planar.edges (asGraph_simple _) n

end
end Xu.UnitDistances
