import XuGraph.Chapter02.Computation.ByClauses
import XuGraph.Chapter02.Computation.SteinerCheck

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
abbrev places (n m : ℕ) := n+m+1

abbrev stations (n m : ℕ) := Fin (places n m + 2*m)
variable {L : LiteralTable} {x y : stations n m} {w : Valuation}
open Set

def station (i : Fin (places n m)) : stations n m := ⟨i,by omega⟩

def rootNode (n m : ℕ) : stations n m := ⟨0,by unfold places;omega⟩

def needVar (n : ℕ) (j : Fin m) : stations n m :=
  ⟨j.val+1,by unfold places;omega⟩

def needClause (m : ℕ) (i : Fin n) : stations n m :=
  ⟨m+1+i.val,by unfold places;omega⟩

def offer (n : ℕ) (j : Fin m) (b : Bool) : stations n m :=
  ⟨places n m + 2*j.val + (if b then 0 else 1),by split <;> omega⟩

def needs (n m : ℕ) : Set (stations n m) := {v | v.val < places n m}

def turn (n m : ℕ) (L : LiteralTable) (i j : ℕ) :=
  let v := j - places n m
  i < places n m ∧ places n m ≤ j ∧
    (i = 0 ∨ i = v/2 + 1 ∨ m+1 ≤ i ∧ L (i-(m+1)) (v/2) (bit (v%2 = 0)))

def incidence (n m : ℕ) (L : LiteralTable) (i j : ℕ) :=
  turn n m L i j ∨ turn n m L j i

theorem station_inj : Injective (station (n := n) (m := m)) :=
  fun _ _ h => Fin.ext (congrArg (fun v : stations n m => v.val) h)

theorem offer_inj {i j : Fin m} {b c : Bool} (e : offer n i b = offer n j c) :
    i = j ∧ b = c := by
  have l := congrArg Fin.val e
  cases b <;> cases c <;> simp [offer,Fin.ext_iff] at l ⊢ <;> omega

theorem needs_range : needs n m = range station := by
  ext x
  exact ⟨fun h => ⟨⟨x.val,h⟩,rfl⟩,fun ⟨i,e⟩ => e ▸ i.isLt⟩

theorem root_mem : rootNode n m ∈ needs n m := Nat.succ_pos _
theorem variable_mem (j : Fin m) : needVar n j ∈ needs n m := by
  change j.val+1 < n+m+1
  omega

theorem clause_mem (i : Fin n) : needClause m i ∈ needs n m := by
  change m+1+i.val < n+m+1
  omega

theorem offer_not (j : Fin m) (b : Bool) : offer n j b ∉ needs n m := by
  simp only [needs,mem_setOf,offer]
  omega

theorem needs_cases (h : x ∈ needs n m) :
    x = rootNode n m ∨ (∃ j, x = needVar n j) ∨ ∃ i, x = needClause m i := by
  change x.val < n+m+1 at h
  by_cases t : x.val = 0
  · exact .inl (Fin.ext t)
  by_cases d : x.val ≤ m
  · exact .inr (.inl ⟨⟨x.val-1,by omega⟩,Fin.ext (by simp [needVar];omega)⟩)
  exact .inr (.inr ⟨⟨x.val-(m+1),by omega⟩,Fin.ext (by simp [needClause];omega)⟩)

theorem offers_all (a : x ∉ needs n m) : ∃ j b, x = offer n j b := by
  change ¬x.val < places n m at a
  have l := x.isLt
  refine ⟨⟨(x.val-places n m)/2,by omega⟩,decide ((x.val-places n m)%2 = 0),Fin.ext ?_⟩
  simp only [offer,decide_eq_true_eq]
  split <;> omega

theorem incidence_iff (h : x ∈ needs n m) (j : Fin m) (b : Bool) :
    incidence n m L x.val (offer n j b).val ↔
      x.val = 0 ∨ x.val = j.val+1 ∨ m+1 ≤ x.val ∧ L (x.val-(m+1)) j.val b := by
  have r : ¬(offer n j b).val < places n m := offer_not _ _
  change x.val < places n m at h
  have d : ((offer n j b).val - places n m)/2 = j.val := by
    simp only [offer];split <;> omega
  have e : bit (((offer n j b).val - places n m)%2 = 0) = b := by
    cases b <;> simp [offer]
    omega
  simp only [incidence,turn,h,r,d,e,le_of_not_gt r,true_and,false_and,or_false]

def provider (n : ℕ) (w : Valuation) (j : Fin m) : stations n m := offer n j (w j)

def chosenNodes (n m : ℕ) (w : Valuation) : Set (stations n m) :=
  needs n m ∪ range (provider n w)

theorem chosen_size (n m : ℕ) (w : Valuation) :
    (chosenNodes n m w).ncard = places n m + m := by
  have d : Disjoint (needs n m) (range (provider n w)) := by
    apply disjoint_left.mpr
    rintro _ a ⟨j,rfl⟩
    exact offer_not _ _ a
  have t : Injective (provider (m := m) n w) := fun _ _ e => (offer_inj e).1
  rw [chosenNodes,ncard_union_eq d,needs_range,ncard_range_of_injective station_inj,
    ncard_range_of_injective t]
  simp

end

end Xu.Complexity.Stack
