import XuGraph.Chapter07.GrayPowerTwo
import Mathlib.GroupTheory.SpecificGroups.Quaternion

namespace Xu
open Finset
open scoped Classical
section
namespace Flags.Cubic

namespace Eight
open QuaternionGroup
abbrev H := QuaternionGroup 2

def I : H := a 1
def J : H := xa 0
def K : H := I * J

def labels : List H := [1,I,J,K,a 2,I⁻¹,J⁻¹,K⁻¹]
def steps : List H := [1,I,J]

def code (x : H) := labels.idxOf x

def rotate : H → H
  | a i => if i = 0 then 1 else if i = 1 then K else if i = 2 then a 2 else K⁻¹
  | xa i => if i = 0 then I⁻¹ else if i = 1 then J else if i = 2 then I else J⁻¹

def reverse (x : H) := K * x * K⁻¹
def pair (x y : H) := x⁻¹*y ∈ steps
instance : DecidableRel pair := fun x y => inferInstanceAs (Decidable (x⁻¹*y ∈ steps))

theorem ordered : labels.Nodup ∧ labels.length = 8 ∧ (∀ g, g ∈ labels) ∧
    ∀ g, labels[code g]? = some g := by decide +kernel

theorem square : I^2 = a 2 ∧ J^2 = a 2 ∧ K^2 = a 2 ∧ J*I = K⁻¹ ∧ I*J ≠ J*I := by
  decide +kernel

theorem cycle : (∀ g h, rotate (g*h) = rotate g * rotate h) ∧
    (∀ g, rotate (rotate (rotate g)) = g) ∧ rotate I = J*I⁻¹ ∧ rotate J = I⁻¹ ∧
    (∀ g h, pair g h ↔ pair (rotate g) (rotate h*I)) := by decide +kernel

theorem conjugation : (∀ g, reverse (reverse g) = g) ∧ reverse I = I⁻¹ ∧ reverse J = J⁻¹ ∧
    (∀ g h, pair g h ↔ pair (reverse h) (reverse g)) := by decide +kernel

theorem dual : Dual pair := by
  let e : H ≃ H := ⟨reverse,reverse,conjugation.1,conjugation.1⟩
  exact ⟨e,e,conjugation.2.2.2⟩

theorem transitive : Transitive pair := by
  have p : ∀ g h s t, pair g h → pair s t →
      ∃ a : H, ∃ n : Fin 3, a * rotate^[n.val] g = s ∧
        a * (fun k => rotate k*I)^[n.val] h = t := by
    have local_move : ∀ h t, pair 1 h → pair 1 t →
        ∃ n : Fin 3, (fun k => rotate k*I)^[n.val] h = t := by decide +kernel
    intro g h s t l r
    have left (z u b : H) : pair (b*z) (b*u) ↔ pair z u := by simp [pair,mul_assoc]
    obtain ⟨n,v⟩ := local_move (g⁻¹*h) (s⁻¹*t)
      (by simpa using (left _ _ g⁻¹).mpr l) (by simpa using (left _ _ s⁻¹).mpr r)
    let f (k : H) := rotate k*I
    exact by
      refine ⟨s*(rotate^[n.val] g)⁻¹,n,by simp,?_⟩
      have u : ∀ (n : Fin 3) (g h : H), f^[n.val] (g⁻¹*h) =
          (rotate^[n.val] g)⁻¹*f^[n.val] h := by decide +kernel
      change f^[n.val] (g⁻¹*h) = _ at v
      rw [u] at v
      rw [mul_assoc,show (rotate^[n.val] g)⁻¹*f^[n.val] h = _ from v,mul_inv_cancel_left]
  intro g h s t l r
  obtain ⟨b,n,i,j⟩ := p g h s t l r
  let e : Equiv.Perm H := ⟨rotate,rotate ∘ rotate,cycle.2.1,cycle.2.1⟩
  let d := e.trans (Equiv.mulRight I)
  refine ⟨(e^n.val).trans (Equiv.mulLeft b),(d^n.val).trans (Equiv.mulLeft b),?_,i,j⟩
  intro x y
  have a : ∀ z u, pair (b*z) (b*u) ↔ pair z u := by intros;simp [pair,mul_assoc]
  change pair x y ↔ pair (b*(e^n.val) x) (b*(d^n.val) y)
  rw [a]
  induction n.val with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact ih.trans (cycle.2.2.2.2 _ _)

theorem sizes : (diagram pair).order = 16 ∧ (diagram pair).Simple ∧
    (diagram pair).Regular 3 ∧ (diagram pair).EdgeTransitive :=
  ⟨by simp [UGraph.order,H,QuaternionGroup.card],simple _,
    regular (by decide +kernel) (by decide +kernel),transitive.edge⟩

theorem vertices : (diagram pair).VertexTransitive := by
  obtain ⟨p,q,w⟩ := dual
  let e := (Equiv.sumCongr p q).trans (Equiv.sumComm _ _)
  have f : e ∈ (diagram pair).pointGroup := by
    rintro (x|x) (y|y) <;> simp [e,lr,ll,rr,rl] <;> exact w _ _
  have l (u : H) : PointSimilar (diagram pair).Adj (.inl 1) (.inl u) := by
    have i : Iso pair (Equiv.mulLeft u) (Equiv.mulLeft u) := by
      intro x y
      simp [pair,mul_assoc]
    exact ⟨⟨_,i.action⟩,by simp⟩
  have k (v) : PointSimilar (diagram pair).Adj (.inl 1) v := by
    rcases v with u|u
    · exact l u
    obtain ⟨a,rfl⟩ := p.surjective u
    exact (l a).trans ⟨⟨e,f⟩,rfl⟩
  exact fun a b => (k a).symm.trans (k b)

theorem not_semisymmetric : ¬ (diagram pair).Semisymmetric := fun h => h.2.2 vertices

end Eight

end Flags.Cubic

end
end Xu
