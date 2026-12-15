import XuGraph.Chapter07.GrayComponent

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}


def preserve (F : V → V → Prop) (c : V → Prop) : Subgroup (relGroup F) where
  carrier := {g | ∀ x, c (g.val x) ↔ c x}
  one_mem' _ := Iff.rfl
  mul_mem' := by
    intro f g a b x
    exact (a (g.val x)).trans (b x)
  inv_mem' := fun {g} h x => by simpa using (h (g.val.symm x)).symm

def above (F : V → V → Prop) (π : V → W) : Subgroup (relGroup F) where
  carrier := {g | ∀ x, π (g.val x) = π x}
  one_mem' _ := rfl
  mul_mem' := by
    intro f g a b x
    exact (a (g.val x)).trans (b x)
  inv_mem' := fun {g} h x => by simpa using (h (g.val.symm x)).symm

theorem same_color {c : V → Prop} (r : ∀ x y, ReflTransGen F x y)
    (a : ∀ ⦃x y⦄, F x y → (c x ↔ ¬c y)) (g : relGroup F) (x y : V)
    (h : c x ↔ c y) : c (g.val x) ↔ c (g.val y) := by
  have w : (c (g.val x) ↔ c (g.val y)) ↔ (c x ↔ c y) := by
    clear h
    induction r x y with
    | refl => simp
    | @tail u v _ t ih =>
      have k := a t
      have l := a ((g.property _ _).mp t)
      tauto
  exact w.mpr h

theorem preserve_normal {c : V → Prop} (r : ∀ x y, ReflTransGen F x y)
    (a : ∀ ⦃x y⦄, F x y → (c x ↔ ¬c y)) : (preserve F c).Normal := by
  constructor
  intro f hf g
  change ∀ z, c (f.val z) ↔ c z at hf
  change ∀ x, c ((g * f * g⁻¹).val x) ↔ c x
  intro x
  simpa [relGroup_mul] using same_color r a g _ _ (hf (g.val.symm x))

theorem above_le (F : V → V → Prop) (π : V → W) (c : W → Prop) :
    above F π ≤ preserve F (c ∘ π) := by
  intro g h
  change ∀ x, π (g.val x) = π x at h
  change ∀ x, c (π (g.val x)) ↔ c (π x)
  intro x
  exact iff_of_eq (congrArg c (h x))

structure Projection (F : V → V → Prop) (S : W → W → Prop) (π : V → W) : Prop where
  onto : Function.Surjective π
  edge : ∀ ⦃x y⦄, F x y → S (π x) (π y)
  start : ∀ x y, S (π x) y → ∃ z, F x z ∧ π z = y
  same : ∀ x y, π x = π y → ∃ g : above F π, g.val.val x = y

theorem Projection.maps (h : Projection F S π)
    {g : relGroup F} (w : g ∈ Subgroup.normalizer (above F π : Set (relGroup F))) (i : π x = π y) :
    π (g.val x) = π (g.val y) := by
  obtain ⟨u,rfl⟩ := h.same x y i
  have j := (Subgroup.mem_normalizer_iff.mp w u.val).mp u.property
  change ∀ v, π ((g*u.val*g⁻¹).val v) = π v at j
  simpa [relGroup_mul] using (j (g.val x)).symm

theorem Projection.down (h : Projection F S π)
    {g : relGroup F} (w : g ∈ Subgroup.normalizer (above F π : Set (relGroup F))) (x : V) :
    PointSimilar S (π x) (π (g.val x)) := by
  obtain ⟨t,ht⟩ := Function.surjective_iff_hasRightInverse.mp h.onto
  let q (k : relGroup F) (y : W) := π (k.val (t y))
  have e (k : relGroup F) (l : k ∈ Subgroup.normalizer (above F π : Set (relGroup F))) (y : V) :
      q k (π y) = π (k.val y) := h.maps l (ht (π y))
  have i := (Subgroup.normalizer _).inv_mem w
  have b (k : relGroup F) (l : k ∈ Subgroup.normalizer (above F π : Set (relGroup F))) (v : W) :
      q k (q k⁻¹ v) = v := by
    change q k (π (k.val.symm (t v))) = v
    rw [e k l,Equiv.apply_symm_apply,ht v]
  have r : Function.LeftInverse (q g⁻¹) (q g) := by
    intro v
    simpa using b _ i v
  have adj (k : relGroup F) (l : k ∈ Subgroup.normalizer (above F π : Set (relGroup F)))
      (u v : W) (a : S u v) : S (q k u) (q k v) := by
    obtain ⟨z,j,rfl⟩ := h.start (t u) v (by rwa [ht u])
    rw [e k l]
    exact h.edge ((k.property _ _).mp j)
  let f : Equiv.Perm W := ⟨q g,q g⁻¹,r,b g w⟩
  refine ⟨⟨f,fun u v => ⟨adj g w u v,fun a => ?_⟩⟩,e g w x⟩
  simpa only [r _] using adj g⁻¹ i (q g u) (q g v) a

end Flags.Cubic

end
end Xu
