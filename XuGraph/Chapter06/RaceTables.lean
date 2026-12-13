import XuGraph.Chapter06.DegreeTies

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

namespace Demo

abbrev Point := Fin 10
abbrev Slot := Fin 16

def endpoints (small : Bool) (e : Slot) : Point × Point :=
  if h : e.val < 10 then (⟨e.val,by omega⟩,if small && e.val == 2 then 0 else
    ⟨(e.val+1)%10,by omega⟩) else (0,⟨e.val-(if small then 7 else 8),by split <;> omega⟩)

def star (small : Bool) (x : Point) := univ.filter fun e : Slot =>
  (endpoints small e).1 = x ∨ (endpoints small e).2 = x

def used (small : Bool) (i : Fin 4) := univ.filter fun e : Slot =>
  e.val < (if small then 3 else 10) ∨ (10 ≤ e.val ∧ e.val < 10+2*i.val)

def links (small : Bool) (i : Fin 4) :=
  ((List.finRange 16).filter fun e => e ∈ used small i).map (endpoints small)

def score (small : Bool) (i : Fin 4) (x : Point) :=
  level (star small x) (used small i)

theorem thin : ∀ b, Thin (star b) := by
  unfold Thin
  decide +kernel

theorem tied : ∀ b, Tied (star b) 0 (used b 0) := by
  unfold Tied
  decide +kernel

theorem checked (b : Bool) (i : Fin 4) : Raised (star b) 0 2 (2*i.val) (used b i) := by
  have h : ∀ s t, score s 0 0 ≤ 2 ∧ used s 0 ⊆ used s t ∧
      used s t \ used s 0 ⊆ star s 0 ∧ score s t 0 = score s 0 0 + 2*t.val := by
    decide +kernel
  exact ⟨used b 0,tied b,h b i⟩

theorem gap : ∀ (b : Bool) (i : Fin 4), i ≠ 0 →
    score b i 0 = 2+2*i.val ∧
    (∀ x ≠ 0, score b i x ≤ if b then 2 else 3) ∧
    ∃ x ≠ 0, score b i x = if b then 2 else 3 := by
  decide +kernel

end Demo

end DegreeRace

end Xu.UGraph
