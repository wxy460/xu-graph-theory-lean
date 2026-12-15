import XuGraph.Chapter07.GrayNormal

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

variable {U : Subgroup K}

def Same (p : K →* Equiv.Perm V) (U : Subgroup K) (x y : V) := ∃ g ∈ U, p g x = y

theorem Same.refl (p : K →* Equiv.Perm V) (U : Subgroup K) (x : V) : Same p U x x :=
  ⟨1,U.one_mem,by simp⟩

theorem Same.symm (s : Same p U x y) : Same p U y x := by
  obtain ⟨g,i,rfl⟩ := s
  exact ⟨g⁻¹,U.inv_mem i,by simp⟩

theorem Same.trans (s : Same p U x y) (t : Same p U y z) : Same p U x z := by
  obtain ⟨g,i,rfl⟩ := s
  obtain ⟨k,j,rfl⟩ := t
  exact ⟨k*g,U.mul_mem j i,by simp⟩

theorem Same.move (s : Same p U x y) (r : U.Normal) (g : K) : Same p U (p g x) (p g y) := by
  obtain ⟨t,i,rfl⟩ := s
  exact ⟨_,r.conj_mem t i g,by simp⟩

theorem pair_in_row [Finite W] [Finite K] (h : Board R) (f : FreeOn (q.comp U.subtype))
    (s : Nat.card W ≤ 2 * Nat.card U) (x : V) :
    ∃ a b, R x a ∧ R x b ∧ a ≠ b ∧ Same q U a b := by
  by_contra! w
  let u (a : {z // R x z} × U) := q a.2.val a.1.val
  have k : Function.Injective u := by
    rintro ⟨⟨a,i⟩,g⟩ ⟨⟨b,j⟩,t⟩ m
    change q g.val a = q t.val b at m
    have l : a = b := by
      by_contra n
      exact w a b i j n ⟨t.val⁻¹*g.val,U.mul_mem (U.inv_mem t.property) g.property,by simp [m]⟩
    subst b
    exact Prod.ext rfl (f a m)
  have c := Nat.card_le_card_of_injective _ k
  rw [Nat.card_prod,h.left] at c
  have z := Nat.card_pos (α := U)
  omega

theorem Active.neighbors [Finite W] [Finite K] (d : Active R p q) (h : Board R)
    (f : FreeOn (q.comp U.subtype)) (r : U.Normal) (s : Nat.card W ≤ 2 * Nat.card U)
    (i : R x a) (j : R x b) : Same q U a b := by
  obtain ⟨c,e,m,n,l,t⟩ := pair_in_row h f s x
  have pair (y : W) (k : R x y) : ∃ z, R x z ∧ y ≠ z ∧ Same q U y z := by
    obtain ⟨g,u,rfl⟩ := d.trans x c x y m k
    exact ⟨_,by simpa only [u] using (d.act g x e).mp n,(q g).injective.ne l,t.move r g⟩
  by_cases z : a = b
  · subst b;exact Same.refl _ _ _
  obtain ⟨v,o,w,y⟩ := pair a i
  by_cases k : b = v
  · exact k.symm ▸ y
  obtain ⟨u,p1,p2,p3⟩ := pair b j
  rcases within_three (h.left x) i j o z w k p1 with rfl|rfl|rfl
  · exact p3.symm
  · exact (p2 rfl).elim
  exact y.trans p3.symm

theorem Active.across [Finite V] [Finite K] (d : Active R p q) (h : Board R)
    (f : FreeOn (p.comp U.subtype)) (r : U.Normal) (s : Nat.card V ≤ 2 * Nat.card U)
    (x y : V) : Same p U x y := by
  let P (v : V) := Same p U x v
  let Q (b : W) := ∃ v, R v b ∧ P v
  have t := h.linked P Q (by
    intro v b i
    constructor
    · exact fun e => ⟨v,i,e⟩
    rintro ⟨z,j,e⟩
    exact Same.trans e (d.turn.neighbors h.turn f r s (x := b) (a := z) (b := v) j i))
  obtain ⟨a,j⟩ := h.exists_right x
  exact (t y a).mpr ⟨x,j,Same.refl _ _ _⟩

theorem Active.normal_size [Finite V] [Finite K] (d : Active R p q) (h : Board R)
    (s : IsPGroup 2 U) (r : U.Normal) (b : Nat.card V ≤ 2 * Nat.card U) :
    Nat.card U = Nat.card V := by
  obtain ⟨x,_,_⟩ := h.occurs
  have i := d.normal_free h s r
  apply ((Nat.bijective_iff_injective_and_card (fun g : U => p g.val x)).mp _).2
  refine ⟨i x,fun y => ?_⟩
  obtain ⟨g,t,e⟩ := d.across h i r b x y
  exact ⟨⟨g,t⟩,e⟩

end Flags.Cubic

end
end Xu
