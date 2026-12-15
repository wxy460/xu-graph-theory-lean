-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.
-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.
import XuGraph.Chapter06.Uyar.Phase
import Mathlib.Order.Interval.Finset.Nat

/-!
# Three-color repair by deleting pendant arrows

A vertex has one reserved slot if its prescribed color is a repair color.
Degree plus reserved slots is at most three. Delete an arrow with no incoming
arrow at its tail whenever possible. If there is no such arrow, counting on
the finite set of tails shows that the remaining arrows are disjoint cycles,
with no reservations. Any cycle edge can then be deleted. In reverse order
there are at most two forbidden colors at each insertion.

This implements the rooted tree and unicyclic component argument without
choosing a spanning tree or assuming the graph is nonempty or connected.
-/

namespace Xu.Uyar.Construction
open scoped Classical
open Finset

variable {V : Type*} {p : V → ℕ} {Z : Set V} {q : ℕ} {F : V → V → Prop}

/-- Properties of the repair coloring, required only on the remaining blanks. -/
structure Repaired (p : V → ℕ) (q : ℕ) (F : V → V → Prop) (d : V → V → ℕ) : Prop where
  symm : ∀ x y, d x y = d y x
  valid : ∀ ⦃x y⦄, Blank F x y → q ≤ d x y ∧ d x y < q + 3 ∧ d x y ≠ p x
  proper : ∀ ⦃x y z⦄, Blank F x y → Blank F x z → d x y = d x z → y = z

namespace Repair

def outgoing (F : V → V → Prop) (x : V) : Set V := {y | F x y}

noncomputable def load (p : V → ℕ) (q : ℕ) (F : V → V → Prop) (x : V) :=
  (incoming F x).ncard + (outgoing F x).ncard + if p x < q then 0 else 1

def prune (F : V → V → Prop) (x u v : V) : Prop := F u v ∧ u ≠ x

variable [Fintype V] {x y : V}

theorem out_le (h : Controlled p Z q F) (x : V) : (outgoing F x).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr fun _ a _ b => h.out a b

theorem load_le (h : Controlled p Z q F) (x : V) : load p q F x ≤ 3 := by
  have b := h.bound x
  unfold capacity at b
  unfold load
  by_cases tail : Tail F x
  · obtain ⟨y, e⟩ := tail
    have past := h.past e
    have bound := out_le h x
    rw [if_neg (fun k => k.2 ⟨y, e⟩)] at b
    rw [if_pos past]
    omega
  · have zero : outgoing F x = ∅ := Set.eq_empty_of_forall_notMem fun y e => tail ⟨y, e⟩
    rw [zero, Set.ncard_empty]
    by_cases past : p x < q <;> simp [past, tail] at b ⊢ <;> omega

/-- Deletion preserves the capacity constraint. It may make a past vertex
eligible for a third slot, but can never revoke one. -/
theorem prune_control (h : Controlled p Z q F) (x : V) : Controlled p Z q (prune F x) := by
  refine ⟨fun _ _ a b => h.asymm a.1 b.1, fun _ _ _ a b => h.out a.1 b.1,
    fun _ _ e => h.past e.1, fun _ _ e => h.support e.1, ?_⟩
  intro v
  have sub : incoming (prune F x) v ⊆ incoming F v := fun _ e => e.1
  refine (Set.ncard_le_ncard sub).trans ((h.bound v).trans ?_)
  unfold capacity
  by_cases k : p v < q ∧ ¬Tail F v
  · have no : ¬Tail (prune F x) v := fun ⟨y, e⟩ => k.2 ⟨y, e.1⟩
    rw [if_pos k, if_pos (And.intro k.1 no)]
  · rw [if_neg k]
    split <;> decide

theorem smaller (e : F x y) :
    {u | Tail (prune F x) u}.ncard < {u | Tail F u}.ncard := by
  refine Set.ncard_lt_ncard ⟨fun _ ⟨z, h⟩ => ⟨z, h.1⟩, fun sub => ?_⟩
  obtain ⟨z, h⟩ := sub (show Tail F x from ⟨y, e⟩)
  exact h.2 rfl

theorem head_decreases (p : V → ℕ) (q : ℕ) (e : F x y) :
    load p q (prune F x) y < load p q F y := by
  have si : incoming (prune F x) y ⊂ incoming F y :=
    ⟨fun _ h => h.1, fun sub => (sub e).2 rfl⟩
  have so : outgoing (prune F x) y ⊆ outgoing F y := fun _ h => h.1
  have a := Set.ncard_lt_ncard si
  have b := Set.ncard_le_ncard so
  unfold load
  omega

theorem tail_load (h : Controlled p Z q F) (e : F x y) :
    load p q (prune F x) x ≤ (incoming F x).ncard := by
  have sub : incoming (prune F x) x ⊆ incoming F x := fun _ k => k.1
  have empty : outgoing (prune F x) x = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ k => k.2 rfl
  simpa [load, empty, h.past e] using Set.ncard_le_ncard sub

/-- In the absence of a pendant arrow, choosing a predecessor of every tail
gives an injection of the tails into themselves. Surjectivity uses finiteness.
Every tail thus points to a tail, and each has a unique predecessor. -/
theorem cycle_core (h : Controlled p Z q F)
    (all : ∀ x, Tail F x → ∃ y, F y x) :
    (∀ ⦃a b⦄, F a b → Tail F b) ∧ (∀ b, (incoming F b).ncard ≤ 1) := by
  let D := {x | Tail F x}
  have before (a : D) : ∃ b : D, F b a := by
    obtain ⟨b, hb⟩ := all a a.prop
    exact ⟨⟨b, a, hb⟩, hb⟩
  choose prev hp using before
  have inj : Function.Injective prev := by
    intro a b eq
    have e := hp a
    rw [eq] at e
    exact Subtype.ext (h.out e (hp b))
  have onto := Finite.surjective_of_injective inj
  have pre {a b} (e : F a b) : ∃ v : D, v.val = b ∧ (prev v).val = a := by
    obtain ⟨v, eq⟩ := onto ⟨a, b, e⟩
    have hv := hp v
    rw [eq] at hv
    exact ⟨v, h.out hv e, congrArg Subtype.val eq⟩
  constructor
  · intro a b e
    obtain ⟨v, eq, _⟩ := pre e
    exact eq ▸ v.prop
  · intro b
    refine Set.ncard_le_one_iff_subsingleton.mpr ?_
    intro a ea c ec
    obtain ⟨v, vb, va⟩ := pre ea
    obtain ⟨w, wb, wc⟩ := pre ec
    have eq : v = w := Subtype.ext (vb.trans wb.symm)
    subst w
    exact va.symm.trans wc

/-- Select an edge with at most two remaining forbidden slots in total. -/
theorem peel (h : Controlled p Z q F) (someEdge : ∃ a b, F a b) :
    ∃ x y, F x y ∧ load p q (prune F x) x + load p q (prune F x) y ≤ 2 := by
  by_cases all : ∀ x, Tail F x → ∃ y, F y x
  · obtain ⟨x, y, e⟩ := someEdge
    obtain ⟨heads, one⟩ := cycle_core h all
    obtain ⟨z, yz⟩ := heads e
    have b : load p q F y ≤ 2 := by
      unfold load
      rw [if_pos (h.past yz)]
      have := one y
      have := out_le h y
      omega
    have a := (tail_load h e).trans (one x)
    have c := head_decreases p q e
    exact ⟨x, y, e, by omega⟩
  · push Not at all
    obtain ⟨x, ⟨y, e⟩, leaf⟩ := all
    have zero : incoming F x = ∅ := Set.eq_empty_of_forall_notMem leaf
    have a := tail_load h e
    rw [zero, Set.ncard_empty] at a
    have b := head_decreases p q e
    have c := load_le h y
    exact ⟨x, y, e, by omega⟩

noncomputable def forbidden (p : V → ℕ) (q : ℕ) (F : V → V → Prop)
    (d : V → V → ℕ) (x : V) : Finset ℕ :=
  (incoming F x).toFinset.image (d x) ∪ (outgoing F x).toFinset.image (d x) ∪
    (if p x < q then ∅ else {p x})

theorem forbidden_card (p : V → ℕ) (q : ℕ) (F : V → V → Prop) (d : V → V → ℕ) (x : V) :
    (forbidden p q F d x).card ≤ load p q F x := by
  unfold forbidden load
  rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  · split <;> simp

theorem used {d : V → V → ℕ} (e : Blank F x y) : d x y ∈ forbidden p q F d x := by
  apply mem_union.mpr
  left
  rcases e with e | e
  · exact mem_union.mpr (.inr (mem_image.mpr ⟨y, Set.mem_toFinset.mpr e, rfl⟩))
  · exact mem_union.mpr (.inl (mem_image.mpr ⟨y, Set.mem_toFinset.mpr e, rfl⟩))

theorem avoids {d : V → V → ℕ} {j : ℕ} (lo : q ≤ j) (free : j ∉ forbidden p q F d x) :
    j ≠ p x := by
  rintro rfl
  apply free
  exact mem_union.mpr (.inr (by simp [Nat.not_lt.mpr lo]))

/-- One repair color is available simultaneously at both endpoints. -/
theorem available (p : V → ℕ) (q : ℕ) (F : V → V → Prop) (d : V → V → ℕ)
    (room : load p q F x + load p q F y ≤ 2) :
    ∃ j, q ≤ j ∧ j < q + 3 ∧ j ∉ forbidden p q F d x ∧ j ∉ forbidden p q F d y := by
  have b := (card_union_le _ _).trans
    (Nat.add_le_add (forbidden_card p q F d x) (forbidden_card p q F d y))
  have lt : (forbidden p q F d x ∪ forbidden p q F d y).card < (Ico q (q + 3)).card := by
    rw [Nat.card_Ico]
    omega
  obtain ⟨j, hj, free⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨j, (mem_Ico.mp hj).1, (mem_Ico.mp hj).2, fun k => free (mem_union.mpr (.inl k)),
    fun k => free (mem_union.mpr (.inr k))⟩

omit [Fintype V] in
theorem survives (h : Controlled p Z q F) (e : F x y) {a b : V} (k : Blank F a b)
    (ne : s(a, b) ≠ s(x, y)) : Blank (prune F x) a b := by
  rcases k with k | k
  · left
    refine ⟨k, fun eq => ?_⟩
    subst a
    exact ne (Sym2.eq_iff.mpr (.inl ⟨rfl, h.out k e⟩))
  · right
    refine ⟨k, fun eq => ?_⟩
    subst b
    exact ne (Sym2.eq_iff.mpr (.inr ⟨h.out k e, rfl⟩))

theorem insert_arrow (h : Controlled p Z q F) (e : F x y) {d : V → V → ℕ}
    (old : Repaired p q (prune F x) d)
    (room : load p q (prune F x) x + load p q (prune F x) y ≤ 2) :
    ∃ d', Repaired p q F d' := by
  obtain ⟨j, lo, hi, fx, fy⟩ := available p q _ d room
  have free {a b} (eq : s(a, b) = s(x, y)) : j ∉ forbidden p q (prune F x) d a := by
    rcases Sym2.eq_iff.mp eq with ⟨ax, _⟩ | ⟨ay, _⟩
    · exact ax.symm ▸ fx
    · exact ay.symm ▸ fy
  refine ⟨fun a b => if s(a, b) = s(x, y) then j else d a b, ?_, ?_, ?_⟩
  · intro a b
    rw [show s(a, b) = s(b, a) from Sym2.eq_swap, old.symm a b]
  · intro a b k
    split
    next eq => exact ⟨lo, hi, avoids lo (free eq)⟩
    next ne => exact old.valid (survives h e k ne)
  · intro a b c k l eq
    split at eq <;> split at eq
    next u v =>
      rcases Sym2.eq_iff.mp (u.trans v.symm) with eq | ⟨e₁, e₂⟩
      · exact eq.2
      · exact e₂.trans e₁
    next u v => exact (free u (eq.symm ▸ used (survives h e l v))).elim
    next u v => exact (free v (eq ▸ used (survives h e k u))).elim
    next u v => exact old.proper (survives h e k u) (survives h e l v) eq

end Repair

/-- All the final blanks can be colored from [q, q+3), respecting every
prescribed vertex color, including a prescribed repair color at a root. -/
theorem Controlled.repair [Fintype V] (h : Controlled p Z q F) :
    ∃ d, Repaired p q F d := by
  induction F using (measure (fun R : V → V → Prop => {u | Tail R u}.ncard)).wf.induction with
  | h F ih =>
    by_cases someEdge : ∃ a b, F a b
    · obtain ⟨x, y, e, room⟩ := Repair.peel h someEdge
      obtain ⟨d, old⟩ := ih (Repair.prune F x) (Repair.smaller e) (Repair.prune_control h x)
      exact Repair.insert_arrow h e old room
    · have none {a b} (k : Blank F a b) : False :=
        k.elim (fun e => someEdge ⟨a, b, e⟩) (fun e => someEdge ⟨b, a, e⟩)
      exact ⟨fun _ _ => q, fun _ _ => rfl, fun _ _ k => (none k).elim,
        fun _ _ _ k => (none k).elim⟩

end Xu.Uyar.Construction
