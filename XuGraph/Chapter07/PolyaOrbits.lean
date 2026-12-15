import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Cycle.Basic

namespace Xu
open Finset Equiv MulAction
open scoped Classical
noncomputable section

namespace Polya

variable {G X Y Z : Type*} [Group G] {R : Type*} [CommSemiring R]

abbrev Classes (G X : Type*) [Group G] [MulAction G X] := Quotient (orbitRel G X)

section
variable (G : Type*) [Group G] [MulAction G X]

def orbitOf (x : X) : Classes G X := Quotient.mk _ x

theorem criterion (x y : X) : orbitOf G x = orbitOf G y ↔ ∃ g : G, g • y = x :=
  Quotient.eq.trans (orbitRel_apply.trans mem_orbit_iff)

theorem first (p : Σ g : G, fixedBy X g) :
    (sigmaFixedByEquivOrbitsProdGroup G X p).1 = orbitOf G p.2.val := rfl

variable [Fintype G] [Fintype X]

def orbitSum (G : Type*) [Group G] [MulAction G X] (w : X → R) :=
  letI : Fintype (Classes G X) := Fintype.ofFinite _
  ∑ c : Classes G X, w c.out

def fixedSum (w : X → R) (g : G) :=
  letI : Fintype (fixedBy X g) := Fintype.ofFinite _
  ∑ x : fixedBy X g, w x.val

theorem burnside (w : X → R) (h : ∀ (g : G) (x : X), w (g • x) = w x) :
    ∑ g : G, fixedSum G w g = orbitSum G w * Fintype.card G := by
  letI : Fintype (Classes G X) := Fintype.ofFinite _
  letI (g : G) : Fintype (fixedBy X g) := Fintype.ofFinite _
  calc
    ∑ g : G, fixedSum G w g =
        ∑ p : Σ g : G, fixedBy X g, w p.2.val := by rw [Fintype.sum_sigma]; rfl
    _ = ∑ p : Classes G X × G, w p.1.out := by
      apply Fintype.sum_equiv (sigmaFixedByEquivOrbitsProdGroup G X)
      intro p
      rw [first]
      obtain ⟨g,e⟩ := (criterion G (orbitOf G p.2.val).out p.2.val).mp (Quotient.out_eq _)
      exact (h g _).symm.trans (congrArg w e)
    _ = orbitSum G w * Fintype.card G := by
      rw [Fintype.sum_prod_type,orbitSum,Finset.sum_mul]
      simp [nsmul_eq_mul,mul_comm]

end

abbrev Cycles (p : Equiv.Perm X) := Quotient (Equiv.Perm.SameCycle.setoid p)

def cycleAt (p : Equiv.Perm X) (x : X) : Cycles p := Quotient.mk _ x

theorem cycle_eq (p : Equiv.Perm X) (x y : X) :
    cycleAt p x = cycleAt p y ↔ p.SameCycle x y := Quotient.eq

theorem shifted (p : Equiv.Perm X) (x : X) : cycleAt p (p x) = cycleAt p x :=
  (cycle_eq _ _ _).mpr (Equiv.Perm.SameCycle.refl p x).apply_left

theorem constant [Finite X] {p : Equiv.Perm X} {f : X → Y} (h : ∀ x, f (p x) = f x)
    {x y : X} (s : p.SameCycle x y) : f x = f y := by
  obtain ⟨i,rfl⟩ := s.exists_nat_pow_eq
  clear s
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ',Equiv.Perm.mul_apply,h,ih]

end Polya

end
end Xu
