import XuGraph.Chapter02.Computation.Lanes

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
namespace Lanes
open Xu.Decision
variable {L : LiteralTable} {w : Valuation}
  {j : Fin (m+1)} {i : Fin (n+1)} {c : Fin n}
open Base
variable {σ : Equiv.Perm (Node n m)} {a b : Node n m}

abbrev Path (w : Valuation) (x y : Base n m) := Follow (walk w) x y

def first (w : Valuation) (j : Fin (m+1)) (i : Fin (n+1)) : Base n m :=
  if w j then west j i else east j i

def last (w : Valuation) (j : Fin (m+1)) (i : Fin (n+1)) : Base n m :=
  if w j then east j i else west j i

theorem first_core : walk w (first w j i) = core j i := by
  cases e : w j <;> simp [first,walk,e]

theorem core_last : walk w (core j i) = last w j i := rfl

theorem across : Path w (first w j i) (last w j i) :=
  .head first_core (.single core_last)

theorem next_first (a : w j = true) (t : Fin n) :
    walk w (last w j t.castSucc) = first w j t.succ := by
  simp [walk,first,last,a,Fin.castSucc_ne_last]

theorem prev_first (a : w j = false) (t : Fin n) :
    walk w (last w j t.succ) = first w j t.castSucc := by
  simp [walk,first,last,a]

theorem door_first (w : Valuation) (j : Fin (m+1)) (i : Fin (n+1)) :
    Path w (door j) (first w j i) := by
  cases e : w j with
  | true =>
    induction i using Fin.induction with
    | zero => exact .single (by simp [walk,front,first,e])
    | succ t ih => exact (ih.trans across).tail (next_first e t)
  | false =>
    induction i using Fin.reverseInduction with
    | last => exact .single (by simp [walk,front,first,e])
    | cast t ih => exact (ih.trans across).tail (prev_first e t)

theorem last_door (w : Valuation) (j : Fin (m+1)) (i : Fin (n+1)) :
    Path w (last w j i) (door (bump j)) := by
  cases e : w j with
  | true =>
    induction i using Fin.reverseInduction with
    | last => exact .single (by simp [walk,last,e])
    | cast t ih => exact .head (next_first e t) (across.trans ih)
  | false =>
    induction i using Fin.induction with
    | zero => exact .single (by simp [walk,last,e])
    | succ t ih => exact .head (prev_first e t) (across.trans ih)

theorem door_door (n : ℕ) (w : Valuation) (j : Fin (m+1)) :
    Path (n := n) w (door j) (door (bump j)) :=
  ((door_first _ _ 0).trans across).trans (last_door _ _ _)

theorem link_doors (n : ℕ) (w : Valuation) (j k : Fin (m+1)) :
    Path (n := n) w (door j) (door k) := by
  have startAt (a : Fin (m+1)) : Path (n := n) w (door 0) (door a) := by
    induction a using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.trans (by simpa only [bump_cast] using door_door n w i.castSucc)
  have endAt (a : Fin (m+1)) : Path (n := n) w (door a) (door 0) := by
    induction a using Fin.reverseInduction with
    | last => simpa only [bump_last] using door_door n w (Fin.last m)
    | cast i ih =>
      have e := door_door n w i.castSucc
      rw [bump_cast] at e
      exact e.trans ih
  exact (endAt j).trans (startAt k)

theorem between (w : Valuation) (x : Base n m) :
    ∃ j, Path w (door j) x ∧ Path w x (door (bump j)) := by
  have left (j : Fin (m+1)) (i : Fin (n+1)) :
      Path w (door j) (first w j i) ∧ Path w (first w j i) (door (bump j)) :=
    ⟨door_first _ _ _,across.trans (last_door _ _ _)⟩
  have right (j : Fin (m+1)) (i : Fin (n+1)) :
      Path w (door j) (last w j i) ∧ Path w (last w j i) (door (bump j)) :=
    ⟨(door_first _ _ _).trans across,last_door _ _ _⟩
  cases x with
  | door j => exact ⟨j,.refl,door_door _ _ _⟩
  | core j i => exact ⟨j,(door_first w j i).tail first_core,.head core_last (last_door w j i)⟩
  | west j i =>
    refine ⟨j,?_⟩
    cases e : w j
    · simpa [last,e] using right j i
    simpa [first,e] using left j i
  | east j i =>
    refine ⟨j,?_⟩
    cases e : w j
    · simpa [first,e] using left j i
    simpa [last,e] using right j i

theorem walk_orbit (n m : ℕ) (w : Valuation) : Orbit (walk (n := n) (m := m) w) := by
  intro x y
  obtain ⟨j,_,a⟩ := between w x
  obtain ⟨k,b,_⟩ := between w y
  exact (a.trans (link_doors _ _ _ _)).trans b

def splitHere (n : ℕ) (w : Valuation) (j : Fin (m+1)) (c : Fin n) : Base n m :=
  if w j then east j c.castSucc else west j c.succ

theorem split_injective (f : Fin n → Fin (m+1)) (w : Valuation) :
    Injective (fun c => splitHere n w (f c) c) := by
  intro i j e
  cases x : w (f i) <;> cases y : w (f j) <;> simp [splitHere,x,y] at e
  · exact e.2
  exact e.2

theorem split_law (t : j.val < m) (e : L c.val j.val (w j)) :
    move L (.inl (splitHere n w j c)) (.inr c) ∧
    move L (.inr c) (.inl (walk w (splitHere n w j c))) := by
  cases a : w j <;> rw [a] at e <;>
    simp [splitHere,a,walk,Fin.castSucc_ne_last,move,enter,leave,t,e]

theorem tour_of_sat (h : Satisfied n m L w) : Tour (move (n := n) (m := m) L) := by
  have t (c : Fin n) : ∃ j : Fin (m+1), j.val < m ∧ L c.val j.val (w j) := by
    obtain ⟨j,l,d⟩ := h c c.isLt
    exact ⟨⟨j,by omega⟩,l,d⟩
  choose f hf using t
  exact insert_tour (walk_orbit n m w) (split_injective f w) (walks w)
    (fun c => split_law (hf c).1 (hf c).2)

end Lanes

end

end Xu.Complexity.Stack
