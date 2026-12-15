-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.
-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Choosing options and replacing provisional links

Each row has one or two surviving options. The matching on options pairs the
two points of each orbit. Suppressing a two-option row splices the two halves
of its path. Hence the final one-option rows are precisely where provisional
links are needed. Reversing the suppression replaces each provisional link by
a link across its cut. This also handles a cycle and parallel options.

We use the following certificate of a forest on the component labels C.
For *every* assignment of integer heights to rows one can translate each
component so the ends of each link have equal height. Applying this to a
single indicator gives a cut through just that link. Conversely a new link
across a cut can be met by translating one side of the cut.
-/

namespace Xu.Uyar.Selection
open Function Finset

variable {V : Type*}

private structure Pairing (M : V → V → Prop) : Prop where
  symm : ∀ ⦃a b⦄, M a b → M b a
  uniq : ∀ ⦃a b c⦄, M a b → M a c → b = c

private def splice (M : V → V → Prop) (l r a b : V) : Prop :=
  a ≠ l ∧ a ≠ r ∧ b ≠ l ∧ b ≠ r ∧
  (M a b ∨ (M a l ∧ M r b) ∨ (M a r ∧ M l b))

private theorem Pairing.splice_pair {M : V → V → Prop} (p : Pairing M)
    {l r : V} (hne : l ≠ r) : Pairing (splice M l r) := by
  constructor
  · rintro a b ⟨al, ar, bl, br, h⟩
    refine ⟨bl, br, al, ar, ?_⟩
    rcases h with h | ⟨h, k⟩ | ⟨h, k⟩
    · exact .inl (p.symm h)
    · exact .inr (.inr ⟨p.symm k, p.symm h⟩)
    · exact .inr (.inl ⟨p.symm k, p.symm h⟩)
  · rintro a b c ⟨_, _, bl, br, h⟩ ⟨_, _, cl, cr, k⟩
    rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases k with k | ⟨k, k'⟩ | ⟨k, k'⟩
    · exact p.uniq h k
    · exact (bl (p.uniq h k)).elim
    · exact (br (p.uniq h k)).elim
    · exact (cl (p.uniq k h)).elim
    · exact p.uniq h' k'
    · exact (hne (p.uniq h k)).elim
    · exact (cr (p.uniq k h)).elim
    · exact (hne (p.uniq k h)).elim
    · exact p.uniq h' k'

private def Aligned (S : Finset V) (C f : V → V) (M : V → V → Prop) : Prop :=
  ∀ w : V → ℤ, ∃ d : V → ℤ, ∀ ⦃a b⦄, a ∈ S → b ∈ S → M (f a) (f b) →
    w a + d (C a) = w b + d (C b)

private def Across (S : Finset V) (C f : V → V) (M : V → V → Prop) (x y : V) : Prop :=
  ∃ h : V → ℤ, (∀ ⦃a b⦄, a ∈ S → b ∈ S → M (f a) (f b) → h (C a) = h (C b)) ∧
    ∀ a ∈ S, M y (f a) → h (C x) ≠ h (C a)

private theorem free_end {S : Finset V} {C f : V → V} {M : V → V → Prop} {x y : V}
    (h : ¬∃ a ∈ S, M y (f a)) : Across S C f M x y :=
  ⟨fun _ => 0, fun _ _ _ _ _ => rfl, fun a ha k => (h ⟨a, ha, k⟩).elim⟩

/-- If both options meet selected options, they give a provisional link.
The indicator at one end exhibits a cut separating its two ends. -/
private theorem choose_across {S : Finset V} {C f : V → V} {M : V → V → Prop}
    (p : Pairing M) {x l r : V} (hne : l ≠ r)
    (fresh : ∀ a ∈ S, f a ≠ l ∧ f a ≠ r)
    (inj : Set.InjOn f (↑S : Set V)) (h : Aligned S C f (splice M l r)) :
    Across S C f M x l ∨ Across S C f M x r := by
  classical
  by_cases left : ∃ a ∈ S, M l (f a)
  · obtain ⟨a, ha, al⟩ := left
    by_cases right : ∃ b ∈ S, M r (f b)
    · obtain ⟨b, hb, br⟩ := right
      have hba : b ≠ a := by
        rintro rfl
        exact hne (p.uniq (p.symm al) (p.symm br))
      let w : V → ℤ := fun i => if i = a then 1 else 0
      obtain ⟨d, hd⟩ := h w
      have fa := fresh a ha
      have fb := fresh b hb
      have sep : d (C a) ≠ d (C b) := by
        have eq := hd ha hb ⟨fa.1, fa.2, fb.1, fb.2, .inr (.inl ⟨p.symm al, br⟩)⟩
        simp only [w, if_pos rfl, if_neg hba] at eq
        omega
      have flat : ∀ ⦃i j⦄, i ∈ S → j ∈ S → M (f i) (f j) → d (C i) = d (C j) := by
        intro i j hi hj hij
        have fi := fresh i hi
        have fj := fresh j hj
        have ia : i ≠ a := by
          rintro rfl
          exact fj.1 (p.uniq hij (p.symm al))
        have ja : j ≠ a := by
          rintro rfl
          exact fi.1 (p.uniq (p.symm hij) (p.symm al))
        have eq := hd hi hj ⟨fi.1, fi.2, fj.1, fj.2, .inl hij⟩
        simpa [w, ia, ja] using eq
      by_cases same : d (C x) = d (C a)
      · right
        refine ⟨d, flat, fun i hi k => ?_⟩
        have ib : i = b := inj hi hb (p.uniq k br)
        rw [ib, same]
        exact sep
      · left
        refine ⟨d, flat, fun i hi k => ?_⟩
        have ia : i = a := inj hi ha (p.uniq k al)
        rw [ia]
        exact same
    · exact .inr (free_end right)
  · exact .inl (free_end left)

/-- Translate the side of the cut containing the restored row. -/
private theorem translate {S : Finset V} {C f : V → V} {M : V → V → Prop}
    (p : Pairing M) {x y : V} (inj : Set.InjOn f (↑S : Set V))
    (h : Aligned S C f M) (cut : Across S C f M x y) (w : V → ℤ) :
    ∃ d : V → ℤ, (∀ ⦃a b⦄, a ∈ S → b ∈ S → M (f a) (f b) →
      w a + d (C a) = w b + d (C b)) ∧
      ∀ a ∈ S, M y (f a) → w x + d (C x) = w a + d (C a) := by
  classical
  obtain ⟨d, hd⟩ := h w
  obtain ⟨g, flat, sep⟩ := cut
  by_cases meet : ∃ a ∈ S, M y (f a)
  · obtain ⟨a, ha, ka⟩ := meet
    let shift := w a + d (C a) - (w x + d (C x))
    refine ⟨fun z => d z + if g z = g (C x) then shift else 0, ?_, ?_⟩
    · intro i j hi hj hij
      dsimp only
      rw [flat hi hj hij, ← add_assoc, ← add_assoc, hd hi hj hij]
    · intro i hi k
      have ia : i = a := inj hi ha (p.uniq k ka)
      dsimp only
      rw [ia, if_pos rfl, if_neg (sep a ha ka).symm]
      unfold shift
      omega
  · exact ⟨d, hd, fun a ha k => (meet ⟨a, ha, k⟩).elim⟩

private theorem restore [DecidableEq V] {S : Finset V} {C f : V → V} {M : V → V → Prop}
    (p : Pairing M) {x y : V} (hx : x ∉ S) (inj : Set.InjOn f (↑S : Set V))
    (h : Aligned S C f M) (cut : Across S C f M x y) :
    Aligned (insert x S) C (update f x y) M := by
  intro w
  obtain ⟨d, hd, e⟩ := translate p inj h cut w
  refine ⟨d, ?_⟩
  have upd (a) (ha : a ∈ S) : update f x y a = f a :=
    update_of_ne (by rintro rfl; exact hx ha) _ _
  intro i j hi hj hM
  rcases mem_insert.mp hi with ix | hi'
  · subst i
    rcases mem_insert.mp hj with jx | js
    · rw [jx]
    · rw [update_self, upd j js] at hM
      exact e j js hM
  · rcases mem_insert.mp hj with jx | js
    · subst j
      rw [update_self, upd i hi'] at hM
      exact (e i hi' (p.symm hM)).symm
    · rw [upd i hi', upd j js] at hM
      exact hd hi' js hM

private theorem suppress (P : V → V → Prop) (C : V → V) (S : Finset V)
    (avail : ∀ a ∈ S, ∃ y, P a y)
    (distinct : ∀ ⦃a b y⦄, a ∈ S → b ∈ S → P a y → P b y → a = b)
    (single : ∀ ⦃a b⦄, a ∈ S → b ∈ S → {y | P a y}.Subsingleton →
      {y | P b y}.Subsingleton → C a = C b → a = b)
    (M : V → V → Prop) (p : Pairing M) :
    ∃ f : V → V, (∀ a ∈ S, P a (f a)) ∧ Aligned S C f M := by
  classical
  induction S using Finset.strongInductionOn generalizing M with
  | _ S ih =>
    by_cases double : ∃ x ∈ S, ∃ l r, P x l ∧ P x r ∧ l ≠ r
    · obtain ⟨x, hx, l, r, hl, hr, hne⟩ := double
      let T := S.erase x
      have sub : T ⊆ S := erase_subset _ _
      obtain ⟨f, hf, h⟩ := ih T (erase_ssubset hx)
        (fun a ha => avail a (sub ha))
        (fun _ _ _ ha hb => distinct (sub ha) (sub hb))
        (fun _ _ ha hb => single (sub ha) (sub hb))
        (splice M l r) (p.splice_pair hne)
      have inj : Set.InjOn f (↑T : Set V) := by
        intro a ha b hb eq
        exact distinct (sub ha) (sub hb) (eq ▸ hf a ha) (hf b hb)
      have fresh (a) (ha : a ∈ T) : f a ≠ l ∧ f a ≠ r := by
        have avoid (y) (hy : P x y) : f a ≠ y := by
          intro eq
          exact (mem_erase.mp ha).1 (distinct (sub ha) hx (eq ▸ hf a ha) hy)
        exact ⟨avoid l hl, avoid r hr⟩
      have old : Aligned T C f M := by
        intro w
        obtain ⟨d, hd⟩ := h w
        refine ⟨d, fun a b ha hb k => hd ha hb ?_⟩
        exact ⟨(fresh a ha).1, (fresh a ha).2, (fresh b hb).1, (fresh b hb).2, .inl k⟩
      have choice : ∃ y, P x y ∧ Across T C f M x y := by
        rcases choose_across (x := x) p hne fresh inj h with k | k
        · exact ⟨l, hl, k⟩
        · exact ⟨r, hr, k⟩
      obtain ⟨y, hy, cut⟩ := choice
      refine ⟨update f x y, ?_, ?_⟩
      · intro a ha
        by_cases e : a = x
        · subst a
          rwa [update_self]
        · rw [update_of_ne e]
          exact hf a (mem_erase.mpr ⟨e, ha⟩)
      · have hall := restore p (notMem_erase x S) inj old cut
        rwa [insert_erase hx] at hall
    · have hsingle (a) (ha : a ∈ S) : {y | P a y}.Subsingleton :=
        fun y hy z hz => by
          by_contra hne
          exact double ⟨a, ha, y, z, hy, hz, hne⟩
      have inj : Injective (fun i : S => C i) := by
        intro i j eq
        exact Subtype.ext (single i.prop j.prop (hsingle i i.prop) (hsingle j j.prop) eq)
      have total (a) : ∃ y, a ∈ S → P a y := by
        by_cases ha : a ∈ S
        · obtain ⟨y, hy⟩ := avail a ha
          exact ⟨y, fun _ => hy⟩
        · exact ⟨a, fun k => (ha k).elim⟩
      choose f hf using total
      refine ⟨f, hf, fun w => ?_⟩
      let d := extend (fun i : S => C i) (fun i => -w i) (fun _ => 0)
      have val (a) (ha : a ∈ S) : d (C a) = -w a :=
        inj.extend_apply _ _ ⟨a, ha⟩
      refine ⟨d, fun a b ha hb _ => ?_⟩
      rw [val a ha, val b hb]
      omega

/-- Select one surviving option in each row. Repeated orbits link components
so that all specified row heights can be aligned by translating components. -/
theorem align_options (P : V → V → Prop) (C : V → V) (S : Finset V)
    (avail : ∀ a ∈ S, ∃ y, P a y)
    (distinct : ∀ ⦃a b y⦄, a ∈ S → b ∈ S → P a y → P b y → a = b)
    (single : ∀ ⦃a b⦄, a ∈ S → b ∈ S → {y | P a y}.Subsingleton →
      {y | P b y}.Subsingleton → C a = C b → a = b)
    (m : V → V) (hm : Involutive m) :
    ∃ f : V → V, (∀ a ∈ S, P a (f a)) ∧ ∀ w : V → ℤ, ∃ d : V → ℤ,
      ∀ ⦃a b⦄, a ∈ S → b ∈ S → m (f a) = f b → w a + d (C a) = w b + d (C b) := by
  apply suppress P C S avail distinct single (fun a b => m a = b)
  exact ⟨fun a b h => (congrArg m h).symm.trans (hm a), fun _ _ _ h k => h.symm.trans k⟩

end Xu.Uyar.Selection
