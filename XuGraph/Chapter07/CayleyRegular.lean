import XuGraph.Chapter07.CayleyRepresentation

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Cayley

universe u
variable {R : V → V → Prop} {Γ : Type*} [Group Γ]

def basedModel (l : ∀ x, ¬R x x) (e : ∃ x y, R x y)
    (p : Γ →* relGroup R) (a : V) (t : Function.Bijective fun g => (p g).val a) :
    Model R Γ := by
  let b := Equiv.ofBijective (fun g => (p g).val a) t
  have step (g h : Γ) : R (b g) (b h) ↔ R a (b (g⁻¹ * h)) := by
    change R ((p g).val a) ((p h).val a) ↔ R a ((p (g⁻¹ * h)).val a)
    rw [(p g).property a, ← relGroup_mul,← map_mul,mul_inv_cancel_left]
  have ne : ∃ g, R a (b g) := by
    obtain ⟨x,y,i⟩ := e
    obtain ⟨g,rfl⟩ := b.surjective x
    obtain ⟨h,rfl⟩ := b.surjective y
    exact ⟨_,(step g h).mp i⟩
  have one : b 1 = a := by change (p 1).val a = a;rw [map_one];rfl
  refine ⟨⟨{g | R a (b g)},ne,fun h => l a (by simpa only [one] using (show R a (b 1) from h))⟩,
    b.symm,fun x y => ?_⟩
  change R x y ↔ R a (b ((b.symm x)⁻¹ * b.symm y))
  rw [← step, b.apply_symm_apply,b.apply_symm_apply]

theorem regular_iff {W : Type u} {T : W → W → Prop} (l : ∀ x, ¬T x x) (e : ∃ x y, T x y) :
    HasModel T ↔ ∃ H : Subgroup (relGroup T), ∃ a : W,
      Function.Bijective fun g : H => g.val.val a := by
  constructor
  · rintro ⟨A,ga,⟨r⟩⟩
    let a := r.label.symm 1
    refine ⟨r.act.range,a,?_,?_⟩
    · rintro ⟨p,g,rfl⟩ ⟨q,h,rfl⟩ t
      exact Subtype.ext (congrArg r.act ((r.fromVertex a).injective t))
    intro y
    obtain ⟨g,rfl⟩ := (r.fromVertex a).surjective y
    exact ⟨⟨r.act g,g,rfl⟩,rfl⟩
  rintro ⟨H,a,t⟩
  exact ⟨H,_,⟨basedModel l e H.subtype a t⟩⟩

theorem needs_edge (h : HasModel R) : ∃ x y, R x y := by
  obtain ⟨A,ga,⟨r⟩⟩ := h
  obtain ⟨s,i⟩ := r.steps.nonempty
  refine ⟨r.label.symm 1,r.label.symm s,(r.step _ _).mpr ?_⟩
  simpa using i

end Cayley

end
end Xu
