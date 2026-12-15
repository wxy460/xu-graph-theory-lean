import XuGraph.Chapter02.Computation.Satisfiability

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}

abbrev Construction := ℕ → ℕ → LiteralTable → Word

def Efficient (F : Construction) :=
  ∀ {A : Type} {Γ : Context A} {u v : A → ℕ} {L : Literals A}, Num Γ Γ.size →
    Num Γ u → Num Γ v → Query Γ L → Calc Γ (fun x => F (u x) (v x) (L x))

def viaTable (F : Construction) (x : Word) :=
  let n := field x 0
  let m := field x 1
  let a := positiveTable x n m
  let b := negativeTable x n m
  if TableFormat x n m a b then F n m (readTable a b m) else []

theorem Query.pull {L : Literals A} (h : Query Γ L) (e : Lift Γ Δ r) :
    Query Δ (fun y => L (r y)) := by
  intro C Θ z t
  exact h (e.trans t)

theorem read_query (h : Calc Γ f) (k : Calc Γ g) (l : Num Γ u) :
    Query Γ (fun x => readTable (f x) (g x) (u x)) := by
  intro B Δ r e _ i j hi hj b
  cases b
  · exact (k.up e).cellAt (l.up e) hi hj
  exact (h.up e).cellAt (l.up e) hi hj

theorem Query.signed {L : Literals A} (h : Query Γ L) (s : Num Γ Γ.size)
    (i : Num Γ u) (j : Num Γ v) (a : Test Γ P) :
    Test Γ (fun x => L x (u x) (v x) (bit (P x))) := by
  have e : Lift Γ Γ id := ⟨fun _ => rfl,id,by intros;rfl⟩
  apply (a.ite (h e s i j true) (h e s i j false)).eq
  intro x
  by_cases t : P x <;> simp [t,bit]

theorem Efficient.time {F : Construction} (e : Efficient F) : PolyTime (viaTable F) := by
  have n := input.fieldAt (.const 0)
  have m := input.fieldAt (.const 1)
  have r := input.positiveOf n m
  have s := input.negativeOf n m
  exact Calc.machine ((input.formatOf n m r s).branch (e input.length n m (read_query r s m))
    Calc.nil)

theorem via_table_iff {F : Construction} {L : Problem} (b : [] ∉ L)
    (e : ∀ n m R, F n m R ∈ L ↔ ∃ w, Satisfied n m R w) (x : Word) :
    x ∈ cnfLanguage ↔ viaTable F x ∈ L := by
  rw [cnf_iff]
  dsimp only [viaTable]
  split
  · rename_i t
    rw [e]
    exact and_iff_right t
  rename_i t
  simp [t,b]

theorem Efficient.reduction {F : Construction} {L : Problem} (f : Efficient F) (b : [] ∉ L)
    (e : ∀ n m R, F n m R ∈ L ↔ ∃ w, Satisfied n m R w) :
    Reduces cnfLanguage L := ⟨_,f.time,via_table_iff b e⟩

theorem hard_by_sat {L : Problem} (e : Reduces cnfLanguage L) : NPHard L :=
  fun A h => (cnf_hard A h).trans e

end

end Xu.Complexity.Stack
