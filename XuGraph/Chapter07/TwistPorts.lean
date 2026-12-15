import XuGraph.Chapter07.TwistAdjacency

namespace Xu
open Finset SemidirectProduct
open scoped Classical
noncomputable section

namespace Cayley.Twist
variable {A B C : Type*} [Group A] [Group B] [Group C] {n : ℕ}

variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}
  {φ : B →* MulAut A} {x : A} {T : Finset B}
  (m : Model G.Adj A) (f : W ≃ B)
  (reach : m.steps.carrier = orbit φ x) (unique : Function.Injective fun b => φ b x)

def labels (reach : m.steps.carrier = orbit φ x) (unique : Function.Injective fun b => φ b x) :
    Replacement.Labels G W where
  dest a i := m.label.symm (m.label a * φ (f i) x)
  separate a _ _ h := f.injective (unique (mul_left_cancel (m.label.symm.injective h)))
  onto a c := by
    rw [m.step,reach]
    constructor
    · rintro ⟨b,h⟩
      refine ⟨f.symm b,?_⟩
      change φ b x = (m.label a)⁻¹*m.label c at h
      rw [f.apply_symm_apply, h, mul_inv_cancel_left, m.label.symm_apply_apply]
    rintro ⟨i,e⟩
    refine ⟨f i,?_⟩
    change φ (f i) x = (m.label a)⁻¹*m.label c
    rw [← e, m.label.apply_symm_apply, inv_mul_cancel_left]

theorem labelled (a : V) (i : W) : m.label ((labels m f reach unique).dest a i) =
    m.label a * φ (f i) x := m.label.apply_symm_apply _

theorem step_iff (a c : V) (i : W) :
    (labels m f reach unique).dest a i = c ↔ m.label a * φ (f i) x = m.label c := by
  rw [← labelled m f reach unique,m.label.apply_eq_iff_eq]

theorem port_neighbor (s : G.Simple) (hx : x = x⁻¹) (a c : V) (i j : W) :
    Replacement.next ((labels m f reach unique).ports s) (a,i) = (c,j) ↔
      i = j ∧ m.label a * φ (f i) x = m.label c := by
  rw [Replacement.Labels.next_iff, step_iff, step_iff, same_label hx unique,
    f.apply_eq_iff_eq]

theorem port_edge (s : G.Simple) (hx : x = x⁻¹)
    (inside : ∀ i j, H.Adj i j ↔ (f i)⁻¹ * f j ∈ T) (a c : V) (i j : W) :
    (Replacement.graph ((labels m f reach unique).ports s) H).Adj (a,i) (c,j) ↔
      (pair φ (m.label a) (f i))⁻¹ * pair φ (m.label c) (f j) ∈ steps φ x T := by
  rw [Replacement.adj,port_neighbor m f reach unique s hx, edge,
    m.label.apply_eq_iff_eq, f.apply_eq_iff_eq]
  exact or_congr (and_congr_right' (inside i j)) Iff.rfl

def combined (φ : B →* MulAut A) (x : A) (T : Finset B) (hx : x ≠ 1) (ht : 1 ∉ T) :
    Generators (A ⋊[φ] B) where
  carrier := steps φ x T
  nonempty := ⟨_,left_mem φ x T⟩
  excludes := excludes_one φ hx ht

def network (s : G.Simple) (hx : x = x⁻¹) (ht : 1 ∉ T)
    (inside : ∀ i j, H.Adj i j ↔ (f i)⁻¹ * f j ∈ T)
    (reach : m.steps.carrier = orbit φ x) (unique : Function.Injective fun b => φ b x) :
    Model (Replacement.graph ((labels m f reach unique).ports s) H).Adj (A ⋊[φ] B) where
  steps := combined φ x T (fun e => m.steps.excludes
    (e ▸ reach.symm.subset (self_mem φ x))) ht
  label := (m.label.prodCongr f).trans equivProd.symm
  step a c := port_edge m f reach unique s hx inside a.1 c.1 a.2 c.2

theorem iso (s : G.Simple) (t : H.Simple) (hx : x = x⁻¹)
    (inside : ∀ i j, H.Adj i j ↔ (f i)⁻¹ * f j ∈ T)
    (h : 1 ∉ steps φ x T) (e : invSet (steps φ x T) = steps φ x T) :
    (Replacement.graph ((labels m f reach unique).ports s) H).Isomorphic
      (undirected (steps φ x T) h e) := by
  apply (UGraph.iso_iff (Replacement.simple _ _ s.1 t).2 (UGraph.asGraph_simple _).2).mpr
  refine ⟨(m.label.prodCongr f).trans equivProd.symm,?_⟩
  rintro ⟨a,i⟩ ⟨c,j⟩
  exact (port_edge m f reach unique s hx inside a c i j).trans (adj h e _ _).symm

end Cayley.Twist

end
end Xu
