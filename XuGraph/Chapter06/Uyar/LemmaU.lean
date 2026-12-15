-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.
-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.
import XuGraph.Chapter06.Uyar.OptionForest
import XuGraph.Chapter06.Uyar.Links

/-!
# Lemma U, simultaneous selection

The vertex set can include points which are not rows. We include these as
possible sinks when cutting cycles. In the option graph y at x gives an
arrow from x to m y. After cutting and aligning, the endpoints of every
surviving arrow are in strictly increasing order. When y and m y are both
selected, their two rows have equal rank. Consequently *all* dependencies
in (U2) go uphill, including the extra arrow across a link. This rank
certificate replaces the equivalent argument by a leaf of the link forest.
-/

namespace Xu.Uyar.Selection
open Function

variable {V : Type*} [Fintype V]

private theorem ranked_selection (m : V → V) (hm : Involutive m) (X : Set V)
    (Y : V → Set V) (two : ∀ a ∈ X, ∃ l r, l ∈ Y a ∧ r ∈ Y a ∧ l ≠ r)
    (uniq : ∀ ⦃a b y⦄, a ∈ X → b ∈ X → y ∈ Y a → y ∈ Y b → a = b) :
    ∃ (f : V → V) (rank : V → ℤ), (∀ a ∈ X, f a ∈ Y a) ∧
      (∀ a ∈ X, rank a < rank (m (f a))) ∧
      ∀ a ∈ X, ∀ b ∈ X, m (f a) = f b → rank a = rank b := by
  classical
  let R := fun a b => a ∈ X ∧ ∃ y ∈ Y a, m y = b
  have indeg : ∀ ⦃a b x⦄, R a x → R b x → a = b := by
    rintro a b x ⟨ha, u, hu, eu⟩ ⟨hb, v, hv, ev⟩
    have e := hm.injective (eu.trans ev.symm)
    exact uniq ha hb (e ▸ hu) hv
  obtain ⟨C, d, hC⟩ := cut_cycles R indeg
  let P := fun a y => y ∈ Y a ∧ m y ≠ C a
  have avail (a) (ha : a ∈ X.toFinset) : ∃ y, P a y := by
    obtain ⟨l, r, hl, hr, hne⟩ := two a (Set.mem_toFinset.mp ha)
    by_cases h : m l = C a
    · exact ⟨r, hr, fun k => hne (hm.injective (h.trans k.symm))⟩
    · exact ⟨l, hl, h⟩
  have cut (a) (ha : a ∈ X.toFinset) (hs : {y | P a y}.Subsingleton) : R a (C a) := by
    have ax := Set.mem_toFinset.mp ha
    obtain ⟨l, r, hl, hr, hne⟩ := two a ax
    refine ⟨ax, ?_⟩
    by_cases el : m l = C a
    · exact ⟨l, hl, el⟩
    by_cases er : m r = C a
    · exact ⟨r, hr, er⟩
    exact (hne (hs (show P a l from ⟨hl, el⟩) (show P a r from ⟨hr, er⟩))).elim
  obtain ⟨f, hf, hall⟩ := align_options P C X.toFinset avail
    (fun _ _ _ ha hb u v => uniq (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) u.1 v.1)
    (fun a b ha hb sa sb e => indeg (e ▸ cut a ha sa) (cut b hb sb)) m hm
  obtain ⟨δ, hδ⟩ := hall d
  have keep (a) (ha : a ∈ X) := hf a (Set.mem_toFinset.mpr ha)
  refine ⟨f, fun a => d a + δ (C a), fun a ha => (keep a ha).1, ?_, ?_⟩
  · intro a ha
    obtain ⟨eq, lt⟩ := hC (show R a (m (f a)) from ⟨ha, f a, (keep a ha).1, rfl⟩)
    dsimp only
    rw [eq]
    exact add_lt_add_left (lt (keep a ha).2) _
  · exact fun _ ha _ hb => hδ (Set.mem_toFinset.mpr ha) (Set.mem_toFinset.mpr hb)

/-- Evaluate (U2) by well-founded recursion. An inactive nonfixed row with
no selected mate makes no demand on the choice at its own point. -/
private theorem evaluate (m : V → V) (hm : Involutive m) (X : Set V)
    (f : V → V) (rank : V → ℤ)
    (up : ∀ a ∈ X, rank a < rank (m (f a)))
    (tie : ∀ a ∈ X, ∀ b ∈ X, m (f a) = f b → rank a = rank b) :
    ∃ A : Set V, A ⊆ X ∧ ∀ x ∈ X,
      x ∈ A ↔ x ∉ f '' A ∧ (m x = x ∨ m x ∈ f '' A) := by
  have wf : WellFounded (fun a b => rank a < rank b) := by
    let R := InvImage (· < ·) rank
    letI : IsTrans V R := ⟨fun _ _ _ a b => lt_trans a b⟩
    letI : Std.Irrefl R := ⟨fun x => lt_irrefl (rank x)⟩
    exact Finite.wellFounded_of_trans_of_irrefl R
  let step := fun (x : V) (prev : ∀ a, rank a < rank x → Prop) =>
    x ∈ X ∧ (¬∃ a, ∃ h : rank a < rank x, prev a h ∧ f a = x) ∧
      (m x = x ∨ ∃ a, ∃ h : rank a < rank x, prev a h ∧ f a = m x)
  let A : Set V := {x | wf.fix (C := fun _ => Prop) step x}
  have rule (x) : x ∈ A ↔ x ∈ X ∧
      (¬∃ a, rank a < rank x ∧ a ∈ A ∧ f a = x) ∧
      (m x = x ∨ ∃ a, rank a < rank x ∧ a ∈ A ∧ f a = m x) := by
    change wf.fix (C := fun _ => Prop) step x ↔ _
    rw [wf.fix_eq]
    simp only [step, A, Set.mem_setOf_eq, exists_prop]
  have sub : A ⊆ X := fun x hx => ((rule x).mp hx).1
  refine ⟨A, sub, fun x hx => ?_⟩
  rw [rule]
  constructor
  · rintro ⟨_, no, yes⟩
    constructor
    · rintro ⟨a, ha, ea⟩
      refine no ⟨a, ?_, ha, ea⟩
      rcases yes with fix | ⟨b, lt, hb, eb⟩
      · have lt := up a (sub ha)
        rwa [ea, fix] at lt
      · have eq := tie a (sub ha) b (sub hb) (by rw [ea, eb])
        exact eq ▸ lt
    · rcases yes with fix | ⟨b, _, hb, eb⟩
      · exact .inl fix
      · exact .inr ⟨b, hb, eb⟩
  · rintro ⟨no, yes⟩
    refine ⟨hx, ?_, ?_⟩
    · rintro ⟨a, _, ha, e⟩
      exact no ⟨a, ha, e⟩
    · rcases yes with fix | ⟨a, ha, e⟩
      · exact .inl fix
      · have lt := up a (sub ha)
        rw [e, hm] at lt
        exact .inr ⟨a, lt, ha, e⟩

/-- Two distinct options per row suffice. Extra options are harmless. -/
theorem simultaneous (m : V → V) (hm : Involutive m) (X : Set V)
    (Y : V → Set V) (two : ∀ a ∈ X, ∃ l r, l ∈ Y a ∧ r ∈ Y a ∧ l ≠ r)
    (uniq : ∀ ⦃a b y⦄, a ∈ X → b ∈ X → y ∈ Y a → y ∈ Y b → a = b)
    (avoid : ∀ a ∈ X, ∀ y ∈ Y a, y ≠ a ∧ m y ≠ a) :
    ∃ (f : V → V) (A : Set V), A ⊆ X ∧ (∀ a ∈ X, f a ∈ Y a ∧ f a ≠ a ∧ m (f a) ≠ a) ∧
      ∀ x ∈ X, x ∈ A ↔ x ∉ f '' A ∧ (m x = x ∨ m x ∈ f '' A) := by
  obtain ⟨f, rank, hf, up, tie⟩ := ranked_selection m hm X Y two uniq
  obtain ⟨A, sub, h⟩ := evaluate m hm X f rank up tie
  exact ⟨f, A, sub, fun a ha => ⟨hf a ha, avoid a ha (f a) (hf a ha)⟩, h⟩

end Xu.Uyar.Selection
