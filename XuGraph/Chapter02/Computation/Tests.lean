import XuGraph.Chapter02.Computation.Concatenation

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def bit (p : Prop) := decide p

@[simp] theorem bit_true {p : Prop} : bit p = true ↔ p := by simp [bit]
@[simp] theorem bit_false {p : Prop} : bit p = false ↔ ¬p := by simp [bit]

def Test (Γ : Context A) (P : A → Prop) := Calc Γ fun x => [bit (P x)]

theorem Test.up (h : Test Γ P) (l : Lift Γ Δ r) : Test Δ (fun y => P (r y)) :=
  Calc.up (f := fun x => [bit (P x)]) h l

theorem Test.eq (h : Test Γ P) (e : ∀ x, P x ↔ Q x) : Test Γ Q :=
  (funext fun x => propext (e x) : P = Q) ▸ h

theorem Test.const (p : Prop) : Test Γ (fun _ => p) := Calc.const _

theorem Test.branch (l : Test Γ P) [DecidablePred P] (h : Calc Γ f) (k : Calc Γ g) :
    Calc Γ (fun x => if P x then f x else g x) :=
  (Calc.select (test := fun x => [bit (P x)]) l (fun x => x.getD false) h k).eq (by simp)

theorem Test.choose (l : Test Γ P) [DecidablePred P] (h : Num Γ u) (k : Num Γ v) :
    Num Γ (fun x => if P x then u x else v x) :=
  (l.branch (f := fun x => unary (u x)) (g := fun x => unary (v x)) h k).eq
    (by intro x;by_cases hx : P x <;> simp [hx])

theorem Test.ite {R : A → Prop} (l : Test Γ P) [DecidablePred P] (h : Test Γ Q) (k : Test Γ R) :
    Test Γ (fun x => if P x then Q x else R x) :=
  (l.branch (f := fun x => [bit (Q x)]) (g := fun x => [bit (R x)]) h k).eq
    (by intro x;by_cases hx : P x <;> simp [hx])

theorem Test.not (h : Test Γ P) : Test Γ (fun x => ¬ P x) :=
  (h.ite (.const False) (.const True)).eq (by intro x;by_cases hp : P x <;> simp [hp])

theorem Test.and (h : Test Γ P) (l : Test Γ Q) : Test Γ (fun x => P x ∧ Q x) :=
  (h.ite l (.const False)).eq (by intro x;by_cases hp : P x <;> simp [hp])

theorem Test.or (h : Test Γ P) (l : Test Γ Q) : Test Γ (fun x => P x ∨ Q x) :=
  (h.ite (.const True) l).eq (by intro x;by_cases hp : P x <;> simp [hp])

theorem Test.imp (h : Test Γ P) (l : Test Γ Q) : Test Γ (fun x => P x → Q x) :=
  (h.not.or l).eq (by simp [imp_iff_not_or])

theorem Test.iff (h : Test Γ P) (l : Test Γ Q) : Test Γ (fun x => P x ↔ Q x) :=
  ((h.imp l).and (l.imp h)).eq (by simp [iff_iff_implies_and_implies])

theorem Calc.anyHead (h : Calc Γ f) (q : Option Bool → Bool) :
    Test Γ (fun x => q (f x).head? = true) := by
  apply (h.select q (.const [true]) (.const [false])).eq
  intro x
  cases hq : q (f x).head? <;> simp [hq]

theorem Calc.nilTest (h : Calc Γ f) : Test Γ (fun x => f x = []) :=
  (h.anyHead Option.isNone).eq (by intro x;cases f x <;> simp)

theorem Calc.bitAt (h : Calc Γ f) (k : Num Γ u) :
    Test Γ (fun x => (f x)[u x]? = some true) :=
  ((h.drop k).anyHead (fun b => b.getD false)).eq (by
    intro x
    rw [List.head?_drop]
    cases (f x)[u x]? with
    | none => simp
    | some b => cases b <;> simp)

theorem Num.le (h : Num Γ u) (l : Num Γ v) : Test Γ (fun x => u x ≤ v x) :=
  (Calc.nilTest (f := fun x => unary (u x - v x)) (h.sub l)).eq (by simp [unary,Nat.sub_eq_zero_iff_le])

theorem Num.lt (h : Num Γ u) (l : Num Γ v) : Test Γ (fun x => u x < v x) :=
  (l.le h).not.eq (by simp)

theorem Num.equal (h : Num Γ u) (l : Num Γ v) : Test Γ (fun x => u x = v x) :=
  ((h.le l).and (l.le h)).eq (by simp [le_antisymm_iff])

theorem Num.nonzero (h : Num Γ u) : Test Γ (fun x => 0 < u x) := (Num.const 0).lt h

theorem Num.bex {R : A → ℕ → Prop} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Test Δ (fun y => R (r y) (j y))) :
    Test Γ (fun x => ∃ j < u x, R x j) := by
  have t := l.flatMap (F := fun x i => if R x i then [true] else []) (by
    intro B Δ r e j hj v
    exact (h e hj v).branch (.const [true]) (.const []))
  apply t.nilTest.not.eq
  intro x
  simp [List.flatMap_eq_nil_iff]

theorem Num.ball {R : A → ℕ → Prop} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Test Δ (fun y => R (r y) (j y))) :
    Test Γ (fun x => ∀ j < u x, R x j) :=
  (l.bex (R := fun x i => ¬R x i) (by intro B Δ r e j hj v; exact (h e hj v).not)).not.eq (by simp)

end

end Xu.Complexity.Stack
