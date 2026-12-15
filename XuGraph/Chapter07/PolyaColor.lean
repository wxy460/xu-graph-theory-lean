import XuGraph.Chapter07.PolyaOrbits

namespace Xu
open Finset Equiv MulAction
open scoped Classical
noncomputable section

namespace Polya

variable {G X Y Z : Type*} [Group G] {R : Type*} [CommSemiring R]

structure Paint (ρ : G →* Perm X) (Y : Type*) where
  color : X → Y

variable (ρ : G →* Perm X)

def readPaint (Y : Type*) : Paint ρ Y ≃ (X → Y) where
  toFun := Paint.color
  invFun := Paint.mk
  left_inv _ := rfl
  right_inv _ := rfl

instance [Fintype X] [Fintype Y] : Fintype (Paint ρ Y) :=
  Fintype.ofEquiv _ (readPaint ρ Y).symm

instance : MulAction G (Paint ρ Y) where
  smul g f := ⟨fun x => f.color ((ρ g).symm x)⟩
  one_smul f := by change Paint.mk _ = _; simp
  mul_smul g h f := by
    change Paint.mk (fun x => f.color ((ρ (g*h)).symm x)) = _
    rw [map_mul]
    rfl

theorem fixed_iff (f : Paint ρ Y) (g : G) :
    f ∈ fixedBy (Paint ρ Y) g ↔ ∀ x, f.color ((ρ g) x) = f.color x := by
  rw [mem_fixedBy]
  constructor
  · intro e x
    have h := congrArg (fun t => Paint.color t (ρ g x)) e
    change f.color ((ρ g).symm (ρ g x)) = _ at h
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  intro h
  apply (readPaint ρ Y).injective
  funext x
  change f.color ((ρ g).symm x) = f.color x
  simpa using (h ((ρ g).symm x)).symm

def fixedChoices [Finite X] (g : G) (Y : Type*) :
    (Cycles (ρ g) → Y) ≃ fixedBy (Paint ρ Y) g where
  toFun f := ⟨⟨fun x => f (cycleAt (ρ g) x)⟩,(fixed_iff ρ _ g).mpr fun x =>
    congrArg f (shifted _ x)⟩
  invFun f := fun c => f.val.color c.out
  left_inv f := by
    funext c
    exact congrArg f (Quotient.out_eq c)
  right_inv f := by
    apply Subtype.ext
    apply (readPaint ρ Y).injective
    funext x
    exact constant ((fixed_iff ρ f.val g).mp f.property)
      ((cycle_eq _ _ x).mp (Quotient.out_eq _))

variable [Fintype X]

def mass (w : Y → R) (f : Paint ρ Y) : R := ∏ x, w (f.color x)

theorem invariant (w : Y → R) (g : G) (f : Paint ρ Y) :
    mass ρ w (g • f) = mass ρ w f :=
  (ρ g).symm.prod_comp (fun x => w (f.color x))

def length (p : Perm X) (c : Cycles p) := Fintype.card {x // cycleAt p x = c}

def factor [Fintype Y] (w : Y → R) (p : Perm X) :=
  letI : Fintype (Cycles p) := Fintype.ofFinite _
  ∏ c : Cycles p, ∑ y : Y, w y ^ length p c

theorem cycle_product [Fintype Y] (w : Y → R) (g : G) :
    fixedSum G (mass ρ w) g = factor w (ρ g) := by
  letI : Fintype (Cycles (ρ g)) := Fintype.ofFinite _
  letI : Fintype (fixedBy (Paint ρ Y) g) := Fintype.ofFinite _
  rw [factor,Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (fixedChoices ρ g Y)
  intro f
  change (∏ c : Cycles (ρ g), w (f c) ^ length _ c) = ∏ x, w (f (cycleAt (ρ g) x))
  rw [← Fintype.prod_fiberwise' (cycleAt (ρ g)) (fun c => w (f c))]
  simp [length]

theorem enumeration [Fintype G] [Fintype Y] (w : Y → R) :
    ∑ g : G, factor w (ρ g) = orbitSum G (mass ρ w) * Fintype.card G := by
  rw [← burnside G (mass ρ w) (invariant ρ w)]
  exact sum_congr rfl fun g _ => (cycle_product ρ w g).symm

end Polya

end
end Xu
