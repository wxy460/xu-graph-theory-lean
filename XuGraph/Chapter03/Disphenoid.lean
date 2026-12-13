import XuGraph.Chapter03.RegularClassification

namespace Xu.Space
open Grid UGraph
noncomputable section

def stretch (x : Vec) : Vec := (x.1,x.2.1,2*x.2.2)
def flatten (x : Vec) : Vec := (x.1,x.2.1,x.2.2/2)
theorem undo (x : Vec) : flatten (stretch x) = x := by simp [flatten,stretch]
theorem redo (x : Vec) : stretch (flatten x) = x := by ext <;> simp [flatten,stretch];ring
theorem duality (x y : Vec) : dot (stretch x) (flatten y) = dot x y := by
  simp [dot,stretch,flatten];ring

variable {V E F : Type*} {G : UGraph V E} {D : UGraph F E}

def Surface.stretched (r : Surface G D) : Surface G D where
  X := stretch ∘ r.X
  U := stretch ∘ r.U
  N := flatten ∘ r.N
  midpoint e x y m := by
    change stretch (r.X x) + stretch (r.X y) = (2:ℝ) • stretch (r.U e)
    have h := congrArg stretch (r.midpoint e x y m)
    simp [stretch,mul_add] at h ⊢
    exact h
  distinctX := (Function.LeftInverse.injective undo).comp r.distinctX
  distinctU := (Function.LeftInverse.injective undo).comp r.distinctU
  distinctN := (Function.LeftInverse.injective redo).comp r.distinctN
  support x y := by simp only [Function.comp_apply,duality];exact r.support x y

def Surface.Symmetry (r : Surface G D) (L : Vec ≃ₗ[ℝ] Vec) : Prop :=
  Orthogonal L ∧ L '' Set.range r.X = Set.range r.X ∧ L '' Set.range r.N = Set.range r.N

def Surface.Separately (r : Surface G D) : Prop :=
  (∀ x y, ∃ L : Vec ≃ₗ[ℝ] Vec, r.Symmetry L ∧ L (r.X x) = r.X y) ∧
  (∀ u v, ∃ L : Vec ≃ₗ[ℝ] Vec, r.Symmetry L ∧ L (r.N u) = r.N v)

namespace Disphenoid
def rot (p q : ℝ) (x : Vec) : Vec := (p*x.1,q*x.2.1,p*q*x.2.2)

theorem twice {p q : ℝ} (m : p*p = 1) (n : q*q = 1) : Function.Involutive (rot p q) := by
  intro x
  have t : p*q*(p*q) = 1 := by rw [mul_mul_mul_comm,m,n,one_mul]
  simp only [rot,← mul_assoc p p,← mul_assoc q q,← mul_assoc (p*q) (p*q),m,n,t,one_mul]

def turn (p q : ℝ) (m : p*p = 1) (n : q*q = 1) : Vec ≃ₗ[ℝ] Vec where
  toFun := rot p q
  invFun := rot p q
  left_inv := twice m n
  right_inv := twice m n
  map_add' := by intros;simp [rot,mul_add]
  map_smul' := by intros;ext <;> simp [rot] <;> ring

theorem orth (p q : ℝ) (m : p*p = 1) (n : q*q = 1) : Orthogonal (turn p q m n) := by
  intro x y
  change dot (rot p q x) (rot p q y) = _
  simp only [rot,dot,mul_mul_mul_comm p _ p,mul_mul_mul_comm q _ q,mul_mul_mul_comm (p*q) _ (p*q),m,n,one_mul]

def sign (i : Bool) : ℤ := if i then -1 else 1
def flip (p q : Bool) (x : Golden.Point) : Golden.Point :=
  (Golden.times (sign p,0) x.1,Golden.times (sign q,0) x.2.1,Golden.times (sign p*sign q,0) x.2.2)

theorem convert_flip (p q : Bool) (x : Golden.Point) :
    Golden.scale (1,0) (flip p q x) = rot (sign p) (sign q) (Golden.scale (1,0) x) := by
  simp only [Golden.scale,Golden.point,flip,Golden.read_times]
  simp [rot,Golden.read]

theorem signed (p : Bool) : (sign p : ℝ) * sign p = 1 := by cases p <;> norm_num [sign]

theorem permute :
    (∀ p q x, ∃ y, flip p q (polyTetrahedronX x) = polyTetrahedronX y) ∧
    (∀ p q u, ∃ v, flip p q (polyTetrahedronN u) = polyTetrahedronN v) ∧
    (∀ x y, ∃ p q, flip p q (polyTetrahedronX x) = polyTetrahedronX y) ∧
    (∀ u v, ∃ p q, flip p q (polyTetrahedronN u) = polyTetrahedronN v) := by decide +kernel

theorem onto_range {A : Type*} (f : A → Vec) (L : Vec → Vec) (t : Function.Involutive L)
    (l : ∀ x, ∃ y, L (f x) = f y) : L '' Set.range f = Set.range f := by
  apply Set.Subset.antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    obtain ⟨y,e⟩ := l x
    exact ⟨y,e.symm⟩
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,e⟩ := l x
  exact ⟨_,⟨y,rfl⟩,by rw [← e,t (f x)]⟩

end Disphenoid
end
end Xu.Space
