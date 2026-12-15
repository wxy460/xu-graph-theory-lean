import XuGraph.Chapter07.SharpCounting

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

namespace Sharp
variable {π : B →* Equiv.Perm V} (s : Sharp π) {a b : B}

variable [Fintype V] [Fintype B]

include s in
theorem agree (ha : a = 1 ∨ Free π a) (hb : b = 1 ∨ Free π b)
    (e : π a x = π b x) : a = b := by
  rcases ha with rfl|ha <;> rcases hb with rfl|hb
  · rfl
  · exact (hb x (by simpa using e.symm)).elim
  · exact (ha x (by simpa using e)).elim
  exact (s.unique_free (ha x).symm).unique ⟨rfl,ha⟩ ⟨e.symm,hb⟩

include s in
theorem closed (ha : a = 1 ∨ Free π a) (hb : b = 1 ∨ Free π b) :
    a*b⁻¹ = 1 ∨ Free π (a*b⁻¹) := by
  by_cases h : a = b
  · exact .inl (by simp [h])
  right
  intro z e
  apply h
  apply s.agree (x := π b⁻¹ z) ha hb
  rw [← Equiv.Perm.mul_apply,← map_mul,← Equiv.Perm.mul_apply,← map_mul,
    mul_inv_cancel,map_one]
  exact e

def translations := Subgroup.ofDiv {b | b = 1 ∨ Free π b} ⟨1,.inl rfl⟩
  (fun _ ha _ hb => s.closed ha hb)

theorem member : a ∈ s.translations ↔ a = 1 ∨ Free π a := Iff.rfl

theorem regular (x : V) : Function.Bijective (fun a : s.translations => π a.val x) := by
  constructor
  · intro a b e
    exact Subtype.ext (s.agree a.property b.property e)
  intro y
  by_cases xy : x = y
  · exact ⟨1,by simp [xy]⟩
  obtain ⟨a,⟨i,h⟩,_⟩ := s.unique_free xy
  exact ⟨⟨a,.inr h⟩,i⟩

theorem size (x : V) : Nat.card s.translations = Fintype.card V :=
  (Nat.card_congr (Equiv.ofBijective _ (s.regular x))).trans Nat.card_eq_fintype_card

theorem fixed_free {b : s.translations} (ne : b ≠ 1) : Free π b.val :=
  (s.member.mp b.property).resolve_left fun e => ne (Subtype.ext e)

omit [Fintype V] [Fintype B] in
theorem conjugate_free (c : B) (ha : Free π a) : Free π (c*a*c⁻¹) := by
  intro x e
  obtain ⟨y,rfl⟩ := (π c).surjective x
  apply ha y
  apply (π c).injective
  rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right,map_mul] at e
  exact e

theorem conjugate (x : V) {u v : s.translations} (hu : u ≠ 1) (hv : v ≠ 1) :
    ∃ c : B, c*u.val*c⁻¹ = v.val := by
  have a := s.fixed_free hu
  have b := s.fixed_free hv
  obtain ⟨c,⟨cx,r⟩,_⟩ := s (a x).symm (b x).symm
  refine ⟨c,s.agree (x := π c x) (.inr (conjugate_free c a)) v.property ?_⟩
  rw [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel_right,map_mul,
    Equiv.Perm.mul_apply,r,cx]

end Sharp

end Double

end Replacement

end
end Xu
