-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.
-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.
import Mathlib.Data.Set.Card
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Cutting cycles in the directed graph of options

In a finite relation with at most one incoming arrow at each vertex, choose
one root per weak component. Keep all arrows except those entering the root.
Distance from the root increases strictly along every surviving arrow. The
deleted arrows have different sources in different components.
-/

namespace Xu.Uyar.Selection
open Relation

variable {V : Type*}

private def tops (R : V → V → Prop) (x : V) : Set V :=
  {u | ReflTransGen R u x ∧ ∀ v, ReflTransGen R v x →
    ({z | ReflTransGen R v z} : Set V).ncard ≤ ({z | ReflTransGen R u z} : Set V).ncard}

private theorem tops_nonempty [Fintype V] (R : V → V → Prop) (x : V) :
    (tops R x).Nonempty := by
  classical
  let S := Finset.univ.filter (fun v => ReflTransGen R v x)
  have mem (v) : v ∈ S ↔ ReflTransGen R v x := by simp [S]
  obtain ⟨u, hu, h⟩ := S.exists_max_image (fun v => ({z | ReflTransGen R v z} : Set V).ncard)
    ⟨x, (mem x).2 .refl⟩
  exact ⟨u, (mem u).1 hu, fun v hv => h v ((mem v).2 hv)⟩

/-- The maximal ancestors of both ends of an arrow coincide. If the head is
itself maximal, it reaches the tail, even on a two-cycle. -/
private theorem tops_eq [Finite V] {R : V → V → Prop}
    (uniq : ∀ ⦃u v x⦄, R u x → R v x → u = v)
    {a b : V} (hab : R a b) : tops R a = tops R b := by
  have cases (v) (hv : ReflTransGen R v b) : ReflTransGen R v a ∨ v = b := by
    rcases hv.cases_tail with h | ⟨c, hc, hcb⟩
    · exact .inr h.symm
    · exact .inl (uniq hcb hab ▸ hc)
  have incl : {z | ReflTransGen R b z} ⊆ {z | ReflTransGen R a z} :=
    fun _ hz => ReflTransGen.head hab hz
  ext u
  constructor
  · rintro ⟨hu, h⟩
    refine ⟨hu.tail hab, fun v hv => ?_⟩
    rcases cases v hv with hv' | rfl
    · exact h v hv'
    · exact le_trans (Set.ncard_le_ncard incl) (h a .refl)
  · rintro ⟨hu, h⟩
    refine ⟨?_, fun v hv => h v (hv.tail hab)⟩
    rcases cases u hu with hu' | rfl
    · exact hu'
    · have eq := Set.eq_of_subset_of_ncard_le incl (h a (.single hab))
      have ha : a ∈ {z | ReflTransGen R a z} := .refl
      rw [← eq] at ha
      exact ha

private def route (R : V → V → Prop) (u : V) : ℕ → V → Prop
  | 0, x => x = u
  | n + 1, x => ∃ a, route R u n a ∧ R a x

private theorem has_route {R : V → V → Prop} {u x : V} (h : ReflTransGen R u x) :
    ∃ n, route R u n x := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hn, h⟩

private theorem choice_eq {s t : Set V} (hs : s.Nonempty) (ht : t.Nonempty) (h : s = t) :
    hs.choose = ht.choose := by subst t; rfl

/-- An indegree-one graph becomes ranked after cutting at most one arrow per
component. In particular two cut arrows with the same component label coincide. -/
theorem cut_cycles [Fintype V] (R : V → V → Prop)
    (uniq : ∀ ⦃u v x⦄, R u x → R v x → u = v) :
    ∃ (C : V → V) (d : V → ℤ), ∀ ⦃a b⦄, R a b →
      C a = C b ∧ (b ≠ C a → d a < d b) := by
  classical
  let C := fun x => (tops_nonempty R x).choose
  have reaches (x) : ReflTransGen R (C x) x := (tops_nonempty R x).choose_spec.1
  let dist := fun x => Nat.find (has_route (reaches x))
  refine ⟨C, fun x => (dist x : ℤ), ?_⟩
  intro a b hab
  have eq : C a = C b := choice_eq _ _ (tops_eq uniq hab)
  refine ⟨eq, fun hne => Int.ofNat_lt.mpr ?_⟩
  have hd : route R (C b) (dist b) b := Nat.find_spec (has_route (reaches b))
  rw [← eq] at hd
  generalize dist b = n at hd ⊢
  cases n with
  | zero => exact (hne hd).elim
  | succ k =>
    obtain ⟨c, hc, hcb⟩ := hd
    have ha : route R (C a) k a := uniq hcb hab ▸ hc
    exact Nat.lt_succ_of_le (Nat.find_min' (has_route (reaches a)) ha)

end Xu.Uyar.Selection
