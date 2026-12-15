import XuGraph.Chapter02.Computation.Board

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
open Turing
variable {M : FinTM2}
variable {h : Word → Word} (a : TM2ComputableInPolyTime id id h)

theorem frozen_some {α : Type} {step : α → Option α} {x y : α}
    (e : (flip bind step)^[n] (some x) = some y) :
    (fun z => (step z).getD z)^[n] x = y := by
  induction n generalizing y with
  | zero => exact Option.some.inj e
  | succ n ih =>
    rw [iterate_succ_apply'] at e ⊢
    cases v : (flip bind step)^[n] (some x) with
    | none => rw [v] at e;contradiction
    | some z =>
      rw [v] at e
      change step z = some y at e
      rw [ih v,e]
      rfl

theorem frozen_out {α : Type} {step : α → Option α} {x y : α}
    (e : StateTransition.EvalsToInTime step x (some y) m) (l : m ≤ n) (s : step y = none) :
    (fun z => (step z).getD z)^[n] x = y := by
  have d := e.steps_le_m.trans l
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le d
  rw [Nat.add_comm,iterate_add_apply,frozen_some e.evals_in_steps]
  exact iterate_fixed (by rw [s];rfl) _

def start (M : FinTM2) (b : M.Γ M.k₀ ≃ Bool) (s : Stream) : Board M :=
  ⟨some M.main,M.initialState,update (fun _ _ => none) M.k₀ (fun i => (s i).map b.symm)⟩

def output (M : FinTM2) (b : M.Γ M.k₁ ≃ Bool) (c : Board M) : Stream :=
  fun i => (c.cells M.k₁ i).map b

def history (x : Word) (t : ℕ) : Config a.tm :=
  (tick a.tm)^[t] (initList a.tm (x.map a.inputAlphabet.symm))

theorem initial_board (x : Word) :
    observeCfg a.tm (history a x 0) = start a.tm a.inputAlphabet (fun i => x[i]?) := by
  unfold history observeCfg start
  congr 1
  funext k i
  by_cases e : k = a.tm.k₀
  · subst k
    simp [initList]
  simp [initList,e]

theorem running_board (x : Word) (t : ℕ) :
    observeCfg a.tm (history a x (t+1)) = advance (observeCfg a.tm (history a x t)) := by
  rw [advance_observeCfg,history,iterate_succ_apply']
  rfl

theorem history_length {x : Word} (l : x.length ≤ n) (t : ℕ) (k : a.tm.K) :
    ((history a x t).stk k).length ≤ n + t * width a.tm := by
  induction t generalizing k with
  | zero =>
    by_cases e : k = a.tm.k₀
    · subst k
      simpa [history,initList] using l
    simp [history,initList,e]
  | succ t ih =>
    rw [history,iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact tick_length a.tm (history a x t) ih k

theorem final_state {x : Word} (l : x.length ≤ n) :
    history a x (a.time.eval n) = haltList a.tm ((h x).map a.outputAlphabet.symm) := by
  apply frozen_out (step := a.tm.step) (a.outputsFun x) (mono_eval _ l)
  rfl

theorem last_cells {x : Word} (l : x.length ≤ n) :
    (history a x (a.time.eval n)).stk a.tm.k₁ = (h x).map a.outputAlphabet.symm := by
  rw [final_state a l]
  simp [haltList]

theorem final_length {x : Word} (l : x.length ≤ n) :
    (h x).length ≤ n + a.time.eval n * width a.tm := by
  have v := history_length a l (a.time.eval n) a.tm.k₁
  rwa [last_cells a l,List.length_map] at v

theorem final_output {x : Word} (l : x.length ≤ n) (i : ℕ) :
    output a.tm a.outputAlphabet (observeCfg a.tm (history a x (a.time.eval n))) i = (h x)[i]? := by
  simp [output,observeCfg,last_cells a l]

end

end Xu.Complexity.Stack
