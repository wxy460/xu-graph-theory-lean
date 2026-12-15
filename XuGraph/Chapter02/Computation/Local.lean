import XuGraph.Chapter02.Computation.ClauseBlocks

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

def Local (Γ : Context A) (F : A → Valuation → Prop) :=
  Clauses Γ F ∧ Clauses Γ (fun x w => ¬F x w)

theorem Local.pos (h : Local Γ F) : Clauses Γ F := h.1

theorem Local.eq (h : Local Γ F) (v : ∀ x w, F x w ↔ G x w) : Local Γ G :=
  ⟨h.1.eq v,h.2.eq (fun x w => not_congr (v x w))⟩

theorem Local.up (h : Local Γ F) (e : Lift Γ Δ r) : Local Δ (fun y w => F (r y) w) :=
  ⟨h.1.up e,h.2.up e⟩

theorem Test.localTest (h : Test Γ P) : Local Γ (fun x _ => P x) :=
  ⟨h.clauses,h.not.clauses⟩

theorem Local.const (p : Prop) : Local Γ (fun _ _ => p) := (Test.const p).localTest

theorem Local.not (h : Local Γ F) : Local Γ (fun x w => ¬F x w) :=
  ⟨h.2,h.1.eq (by simp)⟩

theorem Local.and (h : Local Γ F) (k : Local Γ G) : Local Γ (fun x w => F x w ∧ G x w) :=
  ⟨h.1.and k.1,(h.2.or k.2).eq (by intro x w;tauto)⟩

theorem Local.or (h : Local Γ F) (k : Local Γ G) : Local Γ (fun x w => F x w ∨ G x w) :=
  ⟨h.1.or k.1,(h.2.and k.2).eq (by intro x w;tauto)⟩

theorem Local.imp (h : Local Γ F) (k : Local Γ G) : Local Γ (fun x w => F x w → G x w) :=
  (h.not.or k).eq (by simp [imp_iff_not_or])

theorem Local.allFinset (s : Finset α) {Q : A → Valuation → α → Prop}
    (h : ∀ i, Local Γ (fun x w => Q x w i)) :
    Local Γ (fun x w => ∀ i ∈ s, Q x w i) := by
  induction s using Finset.induction_on with
  | empty => exact (Local.const True).eq (by simp)
  | @insert i s _ ih => exact ((h i).and ih).eq (by simp)

theorem Local.all [Finite α] {Q : A → Valuation → α → Prop}
    (h : ∀ i, Local Γ (fun x w => Q x w i)) : Local Γ (fun x w => ∀ i, Q x w i) := by
  letI := Fintype.ofFinite α
  exact (Local.allFinset Finset.univ h).eq (by simp)

theorem Local.any [Finite α] {Q : A → Valuation → α → Prop}
    (h : ∀ i, Local Γ (fun x w => Q x w i)) : Local Γ (fun x w => ∃ i, Q x w i) :=
  (Local.all (Q := fun x w i => ¬ Q x w i) (fun i => (h i).not)).not.eq (by simp)

def Obs (Γ : Context A) (f : A → Valuation → α) :=
  ∀ a, Local Γ (fun x w => f x w = a)

theorem Obs.const (a : α) : Obs Γ (fun _ _ => a) := fun b => Local.const (a = b)

theorem Obs.eq {h : A → Valuation → α} (t : Obs Γ f₀) (e : ∀ x w, f₀ x w = h x w) : Obs Γ h :=
  (funext fun x => funext (e x)) ▸ t

theorem Obs.up (t : Obs Γ f₀) (e : Lift Γ Δ r) : Obs Δ (fun y w => f₀ (r y) w) :=
  fun a => (t a).up e

theorem Obs.casesOn [Finite α] {H : A → Valuation → α → Prop}
    (s : Obs Γ f₀) (h : ∀ a, Local Γ (fun x w => H x w a)) :
    Local Γ (fun x w => H x w (f₀ x w)) :=
  (Local.any (Q := fun x w a => f₀ x w = a ∧ H x w a)
    (fun a => (s a).and (h a))).eq (by simp)

theorem Obs.bind [Finite α] {H : A → Valuation → α → β}
    (s : Obs Γ f₀) (h : ∀ a, Obs Γ (fun x w => H x w a)) :
    Obs Γ (fun x w => H x w (f₀ x w)) :=
  fun b => s.casesOn (H := fun x w a => H x w a = b) (fun a => h a b)

theorem Obs.map [Finite α] (s : Obs Γ f₀) (k : α → β) :
    Obs Γ (fun x w => k (f₀ x w)) :=
  s.bind (H := fun _ _ => k) (fun a => .const (k a))

theorem Obs.map₂ [Finite α] [Finite β] (s : Obs Γ f₀) (t : Obs Γ g₀) (k : α → β → γ) :
    Obs Γ (fun x w => k (f₀ x w) (g₀ x w)) :=
  s.bind (H := fun x w a => k a (g₀ x w)) (fun a => t.map (k a))

theorem Obs.equal [Finite α] {g : A → Valuation → α} (s : Obs Γ f₀) (t : Obs Γ g) :
    Local Γ (fun x w => f₀ x w = g x w) :=
  t.casesOn (H := fun x w a => f₀ x w = a) s

theorem Local.choose {g : A → Valuation → α} (h : Local Γ F)
    [∀ x w, Decidable (F x w)] (s : Obs Γ f₀) (t : Obs Γ g) :
    Obs Γ (fun x w => if F x w then f₀ x w else g x w) := by
  intro a
  apply ((h.and (s a)).or (h.not.and (t a))).eq
  intro x w
  by_cases v : F x w <;> simp [v]

theorem Num.probe (l : Num Γ u) : Obs Γ (fun x w => w (u x)) := by
  intro b
  refine ⟨l.literal b,(l.literal (!b)).eq ?_⟩
  intro x w
  cases e : w (u x) <;> cases b <;> simp [e]

theorem Obs.forall [Finite α] {s : A → Valuation → α → β}
    (h : ∀ a, Obs Γ (fun x w => s x w a)) : Obs Γ s := by
  intro k
  exact (Local.all (Q := fun x w a => s x w a = k a) (fun a => h a (k a))).eq
    (by intro x w;exact funext_iff.symm)


end

end Xu.Complexity.Stack
