import XuGraph.Chapter02.Computation.GraphBits
import XuGraph.Chapter05.TourGap

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
open Salesman
variable {t : ℕ → ℕ} {x : Fin n} {xs : List (Fin n)}

def Permutes (n : ℕ) (t : ℕ → ℕ) :=
  (∀ i < n, t i < n) ∧ ∀ i < n, ∀ j < n, t i = t j → i = j

def Position (x : Fin n) (xs : List (Fin n)) (t : ℕ → ℕ) :=
  ∀ i (h : i < (x :: xs).length), t i = (x :: xs)[i].val

theorem order_of_visits (h : Visits x xs) : ∃ t, Permutes n t ∧ Position x xs t := by
  have a : (x :: xs).length = n := by rw [List.length_cons,h.length,Fintype.card_fin]
  let t (i : ℕ) := if h : i < (x :: xs).length then (x :: xs)[i].val else 0
  have p : Position x xs t := fun _ hi => dif_pos hi
  refine ⟨t,⟨fun i hi => ?_,fun i hi j hj e => ?_⟩,p⟩
  · rw [p i (by omega)]
    exact Fin.isLt _
  rw [p i (by omega),p j (by omega)] at e
  exact (h.1.getElem_inj_iff.mp (Fin.ext e))

theorem visits_of_order (a : 0 < n) (h : Permutes n t) :
    ∃ (x : Fin n) (xs : List (Fin n)), Visits x xs ∧ Position x xs t := by
  let e (i : Fin n) : Fin n := ⟨t i.val,h.1 _ i.isLt⟩
  have inj : Injective e := fun i j r =>
    Fin.ext (h.2 _ i.isLt _ j.isLt (congrArg Fin.val r))
  have total : Surjective e := Finite.injective_iff_surjective.mp inj
  have p : ∀ i (hi : i < (List.ofFn e).length), t i = (List.ofFn e)[i].val := by
    intro i hi
    rw [List.getElem_ofFn]
  have d := List.nodup_ofFn_ofInjective inj
  have all (z : Fin n) : z ∈ List.ofFn e := List.mem_ofFn.mpr (total z)
  cases he : List.ofFn e with
  | nil => simp [he] at all;exact (all ⟨0,a⟩).elim
  | cons x xs =>
    rw [he] at d p all
    exact ⟨x,xs,⟨d,all⟩,p⟩

def forward (n i : ℕ) := if i+1 < n then i+1 else 0

theorem forward_lt (hn : 0 < n) (i : ℕ) : forward n i < n := by
  unfold forward
  split <;> omega

theorem pos_first (p : Position x xs t) (h : Visits x xs)
    (i : ℕ) (hi : i < n) :
    ∃ k : i < ((x :: xs) ++ [x]).length,
      (((x :: xs) ++ [x])[i]).val = t i ∧ (((x :: xs) ++ [x])[i+1]'(by
        have l := h.length
        simp at l ⊢
        omega)).val = t (forward n i) := by
  have a : (x :: xs).length = n := by rw [List.length_cons,h.length,Fintype.card_fin]
  refine ⟨by rw [List.length_append,a];omega,?_,?_⟩
  · rw [List.getElem_append_left (by omega)]
    exact (p i _).symm
  unfold forward
  split
  · rw [List.getElem_append_left (by omega)]
    exact (p _ _).symm
  rw [List.getElem_append_right (by omega),p 0 (by simp)]
  simp [a,show i+1-n = 0 by omega]

theorem order_adj {R : Fin n → Fin n → Prop} {S : ℕ → ℕ → Prop}
    (e : ∀ a b, R a b ↔ S a.val b.val) (h : Visits x xs) (p : Position x xs t) :
    (x :: (xs ++ [x])).IsChain R ↔ ∀ i < n, S (t i) (t (forward n i)) := by
  have a := h.length
  rw [Fintype.card_fin] at a
  rw [← List.cons_append,List.isChain_iff_getElem]
  constructor
  · intro r i hi
    obtain ⟨_,l,m⟩ := pos_first p h i hi
    simpa only [e,l,m] using r i (by simp;omega)
  intro r i hi
  have j : i < n := by simp at hi;omega
  obtain ⟨_,l,m⟩ := pos_first p h i j
  rw [e,l,m]
  exact r i j

theorem Num.forwardOf (h : Num Γ u) (l : Num Γ v) : Num Γ (fun x => forward (u x) (v x)) :=
  (l.succ.lt h).choose l.succ (.const 0)


end

end Xu.Complexity.Stack
