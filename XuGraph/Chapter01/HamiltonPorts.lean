import XuGraph.Chapter01.HamiltonOrbit
import Mathlib.Tactic.DeriveFintype

namespace Xu.Decision

inductive Slot where
  | entry | first | second | exit
  deriving DecidableEq, Fintype

open Slot

abbrev Port (V : Type*) := V × Slot

instance : Nonempty Slot := ⟨entry⟩

variable {V : Type*} {R : V → V → Prop} {x y : V}

def link (R : V → V → Prop) : Port V → Port V → Prop
  | (x,entry), (y,first) | (x,first), (y,second) | (x,second), (y,exit) => x = y
  | (x,exit), (y,entry) => R x y
  | _, _ => False

def ports (R : V → V → Prop) (a b : Port V) := link R a b ∨ link R b a

theorem ports_symm : Std.Symm (ports R) := ⟨fun _ _ => Or.symm⟩

def color : Port V → Bool
  | (_,entry) | (_,second) => false
  | (_,first) | (_,exit) => true

theorem port_order [Fintype V] : Fintype.card (Port V) = Fintype.card V * 4 := by
  rw [Fintype.card_prod,show Fintype.card Slot = 4 by decide]

theorem ports_bipartite [Nonempty V] (R : V → V → Prop) :
    (asGraph (ports R)).Bipartite := by
  obtain ⟨x⟩ := ‹Nonempty V›
  refine ⟨color,?_,?_⟩
  · rintro (_|_)
    · exact ⟨(x,entry),rfl⟩
    exact ⟨(x,first),rfl⟩
  rw [asGraph_adj ports_symm]
  rintro ⟨u,i⟩ ⟨v,j⟩
  cases i <;> cases j <;> simp [ports,link,color]

def advance (f : V → V) : Port V → Port V
  | (x,entry) => (x,first)
  | (x,first) => (x,second)
  | (x,second) => (x,exit)
  | (x,exit) => (f x,entry)

theorem Runs.advance_ports {f : V → V} (h : Runs R f) : Runs (ports R) (advance f) := by
  have lift (u v) (p : Follow f u v) : Follow (advance f) (u,entry) (v,entry) := by
    induction p with
    | refl => exact .refl
    | @tail a b _ s ih =>
      change f a = b at s
      subst b
      exact (((ih.tail rfl).tail rfl).tail rfl).tail rfl
  constructor
  · rintro ⟨a,i⟩ ⟨b,j⟩
    have p : Follow (advance f) (a,i) (f a,entry) := by
      cases i
      · exact .head rfl (.head rfl (.head rfl (.single rfl)))
      · exact .head rfl (.head rfl (.single rfl))
      · exact .head rfl (.single rfl)
      exact .single rfl
    have q := p.trans (lift _ _ (h.1 (f a) b))
    cases j
    · exact q
    · exact q.tail rfl
    · exact (q.tail rfl).tail rfl
    exact ((q.tail rfl).tail rfl).tail rfl
  rintro ⟨a,i⟩
  left
  cases i <;> first | rfl | exact h.2 a

variable {σ : Equiv.Perm (Port V)}

theorem Runs.backward (h : Runs (ports R) σ) : Runs (ports R) σ.symm := by
  refine ⟨h.1.symm,fun a => ports_symm.symm _ _ ?_⟩
  simpa using h.2 (σ.symm a)

theorem first_choices (h : Runs (ports R) σ) (x : V) :
    σ (x,first) = (x,entry) ∨ σ (x,first) = (x,second) := by
  have p := h.2 (x,first)
  generalize σ (x,first) = v at *
  obtain ⟨y,i⟩ := v
  cases i <;> simp [ports,link] at p ⊢ <;> first | exact p | exact p.symm

theorem second_choices (h : Runs (ports R) σ) (x : V) :
    σ (x,second) = (x,first) ∨ σ (x,second) = (x,exit) := by
  have p := h.2 (x,second)
  generalize σ (x,second) = v at *
  obtain ⟨y,i⟩ := v
  cases i <;> simp [ports,link] at p ⊢ <;> first | exact p | exact p.symm

theorem exit_choices (h : Runs (ports R) σ) (x : V) :
    σ (x,exit) = (x,second) ∨ ∃ y, σ (x,exit) = (y,entry) ∧ R x y := by
  have p := h.2 (x,exit)
  generalize σ (x,exit) = v at *
  obtain ⟨y,i⟩ := v
  cases i <;> simp [ports,link] at p ⊢ <;> assumption

def Forward (σ : Equiv.Perm (Port V)) (x : V) :=
  σ (x,entry) = (x,first) ∧ σ (x,first) = (x,second) ∧ σ (x,second) = (x,exit)

theorem Forward.leaves (h : Runs (ports R) σ) (p : Forward σ x) :
    ∃ y, σ (x,exit) = (y,entry) ∧ R x y :=
  (exit_choices h x).resolve_left fun k =>
    (show (x,exit) ≠ (x,first) by simp) (σ.injective (k.trans p.2.1.symm))

variable [Fintype V] [Nonempty V]

theorem adjacent_distinct (h : Runs (ports R) σ) (v : Port V) : σ v ≠ σ.symm v := by
  apply h.1.distinct _ v
  rw [port_order]
  have := Fintype.card_pos (α := V)
  omega

theorem oriented (h : Runs (ports R) σ) (k : σ (x,first) = (x,second)) : Forward σ x := by
  have p := (first_choices h.backward x).resolve_right
    (fun e => adjacent_distinct h _ (k.trans e.symm))
  refine ⟨(σ.symm_apply_eq.mp p).symm,k,(second_choices h x).resolve_left ?_⟩
  intro e
  exact adjacent_distinct h _ (e.trans (σ.symm_apply_eq.mpr k.symm).symm)

theorem orientation (h : Runs (ports R) σ) (x : V) : Forward σ x ∨ Forward σ.symm x := by
  rcases first_choices h x with k|k
  · exact .inr (oriented h.backward ((first_choices h.backward x).resolve_left
      (fun e => adjacent_distinct h _ (k.trans e.symm))))
  exact .inl (oriented h k)

theorem propagate (h : Runs (ports R) σ) (p : Forward σ x) (y : V) : Forward σ y := by
  suffices ∀ v : Port V, Follow σ (x,entry) v → Forward σ v.1 from
    this (y,entry) (h.1 _ _)
  intro v r
  induction r with
  | refl => exact p
  | @tail a b _ s ih =>
    change σ a = b at s
    subst b
    obtain ⟨u,i⟩ := a
    change Forward σ u at ih
    cases i
    · rw [ih.1]; exact ih
    · rw [ih.2.1]; exact ih
    · rw [ih.2.2]; exact ih
    obtain ⟨z,m,_⟩ := ih.leaves h
    rw [m]
    apply oriented h
    exact (first_choices h z).resolve_left fun k =>
      (show (z,first) ≠ (u,exit) by simp) (σ.injective (k.trans m.symm))

theorem contract_ports (h : Runs (ports R) σ) (p : ∀ u, Forward σ u) : Tour R := by
  let g (v : V) := (σ (v,exit)).1
  apply Runs.tour (f := g)
  constructor
  · have step (a : Port V) : Follow g a.1 (σ a).1 := by
      obtain ⟨u,i⟩ := a
      cases i
      · rw [(p u).1]
      · rw [(p u).2.1]
      · rw [(p u).2.2]
      exact .single rfl
    have project (a b) (r : Follow σ a b) : Follow g a.1 b.1 := by
      induction r with
      | refl => exact .refl
      | @tail a b _ s ih =>
        change σ a = b at s
        subst b
        exact ih.trans (step a)
    intro x y
    exact project (x,entry) (y,entry) (h.1 _ _)
  intro v
  obtain ⟨u,m,k⟩ := (p v).leaves h
  unfold g
  rw [m]
  exact k

theorem ports_iff : Tour (ports R) ↔ Tour R := by
  constructor
  · intro t
    obtain ⟨σ,h⟩ := permutation_iff.mp t
    obtain ⟨u⟩ := ‹Nonempty V›
    rcases orientation h u with p|p
    · exact contract_ports h (propagate h p)
    exact contract_ports h.backward (propagate h.backward p)
  intro t
  obtain ⟨f,h⟩ := t.runs
  exact h.advance_ports.tour

end Xu.Decision
