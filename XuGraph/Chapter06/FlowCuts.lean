import XuGraph.Chapter06.ModFlow
import Mathlib.Data.ZMod.Basic

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}

def Closed (D : DGraph V E) (I : Finset E) (S : Set V) :=
  ∀ i ∈ I, D.tail i ∈ S ↔ D.head i ∈ S

def Link (D : DGraph V E) (I : Finset E) (x y : V) :=
  ∀ S : Set V, Closed D I S → x ∈ S → y ∈ S

def comp (D : DGraph V E) (I : Finset E) (x : V) := {y | Link D I x y}

def Touched (D : DGraph V E) (I : Finset E) := {u | ∃ i ∈ I, D.tail i = u ∨ D.head i = u}

def Cross (D : DGraph V E) (S : Set V) (i : E) := ¬(D.tail i ∈ S ↔ D.head i ∈ S)

def Single (D : DGraph V E) (I : Finset E) (S : Set V) (i : E) :=
  i ∈ I ∧ Cross D S i ∧ ∀ j ∈ I, Cross D S j → j = i

def Rooted (D : DGraph V E) (I : Finset E) (U : Set V) :=
  ∀ ⦃S i⦄, Single D I S i → ∃ x ∈ S, x ∈ U

def Active (D : DGraph V E) (I : Finset E) (U : Set V) (x : V) :=
  x ∈ U ∧ ∃ y ∈ U, x ≠ y ∧ Link D I x y

theorem Closed.compl (h : Closed D I S) : Closed D I Sᶜ :=
  fun j a => not_congr (h j a)

theorem Closed.inter (h : Closed D I S) (l : Closed D I T) : Closed D I (S ∩ T) :=
  fun j a => and_congr (h j a) (l j a)

theorem Closed.diff (h : Closed D I S) (l : Closed D I T) : Closed D I (S \ T) :=
  h.inter l.compl

theorem Closed.mono (h : Closed D I S) (l : J ⊆ I) : Closed D J S :=
  fun i a => h i (l a)

theorem Link.refl : Link D I x x := fun _ _ => id

theorem Link.symm (h : Link D I x y) : Link D I y x := by
  intro S s a
  by_contra l
  exact h _ s.compl l a

theorem Link.trans (h : Link D I x y) (g : Link D I y z) : Link D I x z :=
  fun _ s a => g _ s (h _ s a)

theorem Link.mem (h : Link D I x y) (s : Closed D I S) : x ∈ S ↔ y ∈ S :=
  ⟨h _ s,h.symm _ s⟩

theorem Link.mono (h : Link D I x y) (l : I ⊆ J) : Link D J x y :=
  fun _ s => h _ (s.mono l)

theorem Link.ends (m : i ∈ I) : Link D I (D.tail i) (D.head i) :=
  fun _ h => (h i m).mp

theorem closed_comp : Closed D I (comp D I x) :=
  fun _ m => ⟨fun h => Link.trans h (.ends m),fun h => Link.trans h (Link.ends m).symm⟩

theorem mem_comp : x ∈ comp D I x := Link.refl

theorem link_touch (h : Link D I x y) (n : x ≠ y) : x ∈ Touched D I := by
  by_contra a
  have b : Closed D I {x} := fun j m =>
    ⟨fun l => (a ⟨j,m,.inl l⟩).elim,fun l => (a ⟨j,m,.inr l⟩).elim⟩
  exact n (h _ b rfl : y = x).symm

theorem Cross.compl (s : Cross D S i) : Cross D Sᶜ i :=
  fun e => s (not_iff_not.mp e)

theorem Single.compl (s : Single D I S i) : Single D I Sᶜ i :=
  ⟨s.1,s.2.1.compl,fun j a l => s.2.2 j a fun h => l (not_congr h)⟩

theorem Single.closed [DecidableEq E] (h : Single D I S i) : Closed D (I.erase i) S := by
  intro j a
  by_contra b
  exact (mem_erase.mp a).1 (h.2.2 _ (mem_erase.mp a).2 b)

theorem single_of_closed [DecidableEq E] (a : i ∈ I) (h : Closed D (I.erase i) S)
    (b : Cross D S i) : Single D I S i :=
  ⟨a,b,fun j m t => by by_contra n; exact t (h _ (mem_erase.mpr ⟨n,m⟩))⟩

theorem lift_link [DecidableEq E] (h : Link D I x y) (a : i ∈ I)
    (s : ∀ T, ¬Single D I T i) : Link D (I.erase i) x y := by
  intro S c
  apply h
  intro j b
  by_cases n : j = i
  · subst j
    by_contra v
    exact s S (single_of_closed a c v)
  exact c _ (mem_erase.mpr ⟨n,b⟩)

theorem Rooted.remove [DecidableEq E] (h : Rooted D I U)
    (cover : ∀ x ∈ Touched D J, x ∈ T)
    (keep : ∀ x ∈ U, x ∈ T) : Rooted D (I \ J) T := by
  intro S j a
  by_contra! b
  obtain ⟨x,m,w⟩ := h (S := S) (i := j) (by
    refine ⟨(mem_sdiff.mp a.1).1,a.2.1,fun i l u => ?_⟩
    by_cases r : i ∈ J
    · exact (u ⟨fun g => (b _ g (cover _ ⟨i,r,.inl rfl⟩)).elim,
        fun g => (b _ g (cover _ ⟨i,r,.inr rfl⟩)).elim⟩).elim
    exact a.2.2 _ (mem_sdiff.mpr ⟨l,r⟩) u)
  exact b x m (keep x w)

end DGraph.Six

end
end Xu
