-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.
-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.
import XuGraph.Chapter06.Uyar.LemmaU

/-!
# One simultaneous phase

All pairs here are ordered. A blank F y x is directed from its responsible
tail y to its head x. The symmetric relation T is the entire original matching
of the current color t. A phase partitions the union of these two edge sets
into a new directed blank set and a matching safe to color t.
-/

namespace Xu.Uyar.Construction
open Function
open scoped Classical

variable {V : Type*}

/-- A loopless undirected matching, represented by both orientations. -/
structure Matching (T : V → V → Prop) : Prop where
  symm : ∀ ⦃x y⦄, T x y → T y x
  ne : ∀ ⦃x y⦄, T x y → x ≠ y
  uniq : ∀ ⦃x y z⦄, T x y → T x z → y = z

def Blank (F : V → V → Prop) (x y : V) : Prop := F x y ∨ F y x

def Tail (F : V → V → Prop) (x : V) : Prop := ∃ y, F x y

def incoming (F : V → V → Prop) (x : V) : Set V := {y | F y x}

/-- Only a past vertex with no outgoing blank gets a third incoming slot. -/
noncomputable def capacity (p : V → ℕ) (t : ℕ) (F : V → V → Prop) (x : V) :=
  if p x < t ∧ ¬Tail F x then 3 else 2

structure Controlled (p : V → ℕ) (Z : Set V) (t : ℕ) (F : V → V → Prop) : Prop where
  asymm : ∀ ⦃x y⦄, F x y → ¬F y x
  out : ∀ ⦃x y z⦄, F x y → F x z → y = z
  past : ∀ ⦃x y⦄, F x y → p x < t
  support : ∀ ⦃x y⦄, F x y → x ∈ Z
  bound : ∀ x, (incoming F x).ncard ≤ capacity p t F x

/-- All input needed by a single phase, including where to charge new conflicts. -/
structure Batch (p : V → ℕ) (Z : Set V) (t : ℕ) (F T : V → V → Prop) : Prop where
  old : Controlled p Z t F
  edges : Matching T
  separate : ∀ ⦃x y⦄, F x y → ¬T x y
  proper : ∀ ⦃x y⦄, T x y → p x ≠ p y
  conflict : ∀ ⦃x y⦄, T x y → p x = t → x ∈ Z

/-- The matching M which remains after extracting the conflicts N. -/
def residual (p : V → ℕ) (t : ℕ) (T : V → V → Prop) (x y : V) : Prop :=
  T x y ∧ p x ≠ t ∧ p y ≠ t

/-- The full possible heads are exactly the full non-current vertices of T. -/
def rows (p : V → ℕ) (t : ℕ) (F T : V → V → Prop) : Set V :=
  {x | (incoming F x).ncard = capacity p t F x ∧ p x ≠ t ∧ ∃ y, T x y}

variable {p : V → ℕ} {Z : Set V} {t : ℕ} {F T : V → V → Prop}

/-- Swap the ends of the matching and fix all unmatched vertices. -/
private theorem matching_mate {M : V → V → Prop} (h : Matching M) :
    ∃ m : V → V, Involutive m ∧ ∀ x y, M x y ↔ m x = y ∧ x ≠ y := by
  let m := fun x => if e : ∃ y, M x y then e.choose else x
  have move {x y} (e : M x y) : m x = y := by
    have hex : ∃ z, M x z := ⟨y, e⟩
    simp only [m, dif_pos hex]
    exact h.uniq hex.choose_spec e
  have stay (x) (hx : ¬∃ y, M x y) : m x = x := by simp [m, hx]
  refine ⟨m, ?_, ?_⟩
  · intro x
    by_cases hx : ∃ y, M x y
    · obtain ⟨y, e⟩ := hx
      rw [move e, move (h.symm e)]
    · rw [stay x hx, stay x hx]
  · intro x y
    refine ⟨fun e => ⟨move e, h.ne e⟩, ?_⟩
    rintro ⟨rfl, ne⟩
    by_cases hx : ∃ y, M x y
    · obtain ⟨y, e⟩ := hx
      rwa [move e]
    · exact (ne (stay x hx).symm).elim

/-- The simultaneous decisions of Lemma U for this phase. -/
structure Move (p : V → ℕ) (Z : Set V) (t : ℕ) (F T : V → V → Prop) where
  input : Batch p Z t F T
  m : V → V
  mate : ∀ x y, residual p t T x y ↔ m x = y ∧ x ≠ y
  f : V → V
  A : Set V
  sub : A ⊆ rows p t F T
  give : ∀ x ∈ A, F (f x) x
  rule : ∀ x ∈ rows p t F T,
    x ∈ A ↔ x ∉ f '' A ∧ (m x = x ∨ m x ∈ f '' A)

variable [Fintype V]

theorem Batch.plan (h : Batch p Z t F T) : Nonempty (Move p Z t F T) := by
  have hm : Matching (residual p t T) :=
    ⟨fun _ _ e => ⟨h.edges.symm e.1, e.2.2, e.2.1⟩,
      fun _ _ e => h.edges.ne e.1, fun _ _ _ a b => h.edges.uniq a.1 b.1⟩
  obtain ⟨m, inv, mate⟩ := matching_mate hm
  have two (x) (hx : x ∈ rows p t F T) :
      ∃ l r, l ∈ incoming F x ∧ r ∈ incoming F x ∧ l ≠ r := by
    apply (Set.one_lt_ncard_iff (Set.toFinite _)).mp
    rw [hx.1]
    unfold capacity
    split <;> decide
  have avoid (x) (_ : x ∈ rows p t F T) (y) (hy : y ∈ incoming F x) : y ≠ x ∧ m y ≠ x := by
    have ne : y ≠ x := by
      rintro rfl
      exact h.old.asymm hy hy
    exact ⟨ne, fun eq => h.separate hy ((mate y x).mpr ⟨eq, ne⟩).1⟩
  obtain ⟨f, A, sub, opt, rule⟩ := Selection.simultaneous m inv (rows p t F T) (incoming F)
    two (fun _ _ _ _ _ a b => h.old.out a b) avoid
  exact ⟨h, m, mate, f, A, sub, fun x hx => (opt x (sub hx)).1, rule⟩

namespace Move
variable (P : Move p Z t F T)

/-- Each member of B gives up its unique old outgoing arrow. -/
def B : Set V := P.f '' P.A

def paid (x y : V) : Prop := F x y ∧ x ∈ P.B

/-- A current endpoint takes priority. Otherwise only a donor can be a tail. -/
def claims (x y : V) : Prop := p x = t ∨ (p y ≠ t ∧ x ∈ P.B)

/-- Arrows from N and from the removed edges of M. Break a tie of donors by
the order of an enumeration of the vertices. -/
noncomputable def added (x y : V) : Prop :=
  T x y ∧ P.claims x y ∧ (¬P.claims y x ∨ Fintype.equivFin V x < Fintype.equivFin V y)

def remain (x y : V) : Prop := F x y ∧ x ∉ P.B

noncomputable def next (x y : V) : Prop := P.remain x y ∨ P.added x y

noncomputable def kept (x y : V) : Prop := T x y ∧ ¬P.added x y ∧ ¬P.added y x

/-- The new matching of color t. -/
noncomputable def paint (x y : V) : Prop := P.paid x y ∨ P.paid y x ∨ P.kept x y

variable {P} {x y z : V}

omit [Fintype V] in
theorem exclusive (h : x ∈ P.A) : x ∉ P.B := ((P.rule x (P.sub h)).mp h).1

omit [Fintype V] in
theorem donor (h : x ∈ P.B) : Tail F x := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a, P.give a ha⟩

omit [Fintype V] in
theorem donor_past (h : x ∈ P.B) : p x < t := by
  obtain ⟨a, ha⟩ := P.donor h
  exact P.input.old.past ha

omit [Fintype V] in
theorem active (h : P.paid x y) : y ∈ P.A ∧ P.f y = x := by
  obtain ⟨e, a, ha, eq⟩ := h
  subst x
  have ay := P.input.old.out (P.give a ha) e
  subst y
  exact ⟨ha, rfl⟩

theorem added_asymm (h : P.added x y) (k : P.added y x) : False := by
  have lt := h.2.2.resolve_left (not_not.mpr k.2.1)
  have gt := k.2.2.resolve_left (not_not.mpr h.2.1)
  exact lt_asymm lt gt

theorem orient (e : T x y) (c : P.claims x y) : P.added x y ∨ P.added y x := by
  by_cases d : P.claims y x
  · have ne := (Fintype.equivFin V).injective.ne (P.input.edges.ne e)
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact .inl ⟨e, c, .inr lt⟩
    · exact .inr ⟨P.input.edges.symm e, d, .inr gt⟩
  · exact .inl ⟨e, c, .inl d⟩

theorem kept_symm (h : P.kept x y) : P.kept y x :=
  ⟨P.input.edges.symm h.1, h.2.2, h.2.1⟩

theorem untouched (h : P.kept x y) : p x ≠ t ∧ x ∉ P.B ∧ x ∉ P.A := by
  have notX : ¬P.claims x y := fun c => (P.orient h.1 c).elim h.2.1 h.2.2
  have notY : ¬P.claims y x :=
    fun c => (P.orient (P.input.edges.symm h.1) c).elim h.2.2 h.2.1
  have nx : p x ≠ t := fun k => notX (.inl k)
  have ny : p y ≠ t := fun k => notY (.inl k)
  refine ⟨nx, fun b => notX (.inr ⟨ny, b⟩), fun a => ?_⟩
  obtain ⟨eq, ne⟩ := (P.mate x y).mp ⟨h.1, nx, ny⟩
  rcases ((P.rule x (P.sub a)).mp a).2 with fix | b
  · exact ne (fix.symm.trans eq)
  · exact notY (.inr ⟨nx, eq ▸ b⟩)

theorem paint_matching (P : Move p Z t F T) : Matching P.paint := by
  constructor
  · intro x y h
    rcases h with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr (P.kept_symm h))
  · intro x y h
    rintro rfl
    rcases h with h | h | h
    · exact P.input.old.asymm h.1 h.1
    · exact P.input.old.asymm h.1 h.1
    · exact P.input.edges.ne h.1 rfl
  · intro x y z h k
    rcases h with h | h | h <;> rcases k with k | k | k
    · exact P.input.old.out h.1 k.1
    · exact (P.exclusive (P.active k).1 h.2).elim
    · exact ((P.untouched k).2.1 h.2).elim
    · exact (P.exclusive (P.active h).1 k.2).elim
    · exact (P.active h).2.symm.trans (P.active k).2
    · exact ((P.untouched k).2.2 (P.active h).1).elim
    · exact ((P.untouched h).2.1 k.2).elim
    · exact ((P.untouched h).2.2 (P.active k).1).elim
    · exact P.input.edges.uniq h.1 k.1

theorem paint_safe (h : P.paint x y) : p x ≠ t := by
  rcases h with h | h | h
  · exact (P.donor_past h.2).ne
  · exact (P.sub (P.active h).1).2.1
  · exact (P.untouched h).1

theorem next_sub (h : P.next x y) : F x y ∨ T x y :=
  h.elim (fun a => .inl a.1) (fun a => .inr a.1)

theorem paint_sub (h : P.paint x y) : Blank F x y ∨ T x y := by
  rcases h with h | h | h
  · exact .inl (.inl h.1)
  · exact .inl (.inr h.1)
  · exact .inr h.1

theorem cover (P : Move p Z t F T) (h : Blank F x y ∨ T x y) :
    Blank P.next x y ∨ P.paint x y := by
  rcases h with (h | h) | h
  · by_cases b : x ∈ P.B
    · exact .inr (.inl ⟨h, b⟩)
    · exact .inl (.inl (.inl ⟨h, b⟩))
  · by_cases b : y ∈ P.B
    · exact .inr (.inr (.inl ⟨h, b⟩))
    · exact .inl (.inr (.inl ⟨h, b⟩))
  · by_cases a : P.added x y
    · exact .inl (.inl (.inr a))
    by_cases b : P.added y x
    · exact .inl (.inr (.inr b))
    exact .inr (.inr (.inr ⟨h, a, b⟩))

theorem disjoint (h : P.next x y) : ¬P.paint x y := by
  intro k
  rcases h with h | h <;> rcases k with k | k | k
  · exact h.2 k.2
  · exact P.input.old.asymm h.1 k.1
  · exact P.input.separate h.1 k.1
  · exact P.input.separate k.1 h.1
  · exact P.input.separate k.1 (P.input.edges.symm h.1)
  · exact k.2.1 h

theorem next_asymm (h : P.next x y) : ¬P.next y x := by
  intro k
  rcases h with h | h <;> rcases k with k | k
  · exact P.input.old.asymm h.1 k.1
  · exact P.input.separate h.1 (P.input.edges.symm k.1)
  · exact P.input.separate k.1 (P.input.edges.symm h.1)
  · exact P.added_asymm h k

theorem cannot_add (h : P.remain x y) (k : P.added x z) : False := by
  rcases k.2.1 with eq | b
  · exact (P.input.old.past h.1).ne eq
  · exact h.2 b.2

theorem next_out (h : P.next x y) (k : P.next x z) : y = z := by
  rcases h with h | h <;> rcases k with k | k
  · exact P.input.old.out h.1 k.1
  · exact (P.cannot_add h k).elim
  · exact (P.cannot_add k h).elim
  · exact P.input.edges.uniq h.1 k.1

theorem next_tail (h : P.next x y) : p x < t + 1 ∧ x ∈ Z := by
  rcases h with h | h
  · exact ⟨Nat.lt_succ_of_lt (P.input.old.past h.1), P.input.old.support h.1⟩
  rcases h.2.1 with eq | b
  · exact ⟨Nat.lt_succ_of_le eq.le, P.input.conflict h.1 eq⟩
  · obtain ⟨v, e⟩ := P.donor b.2
    exact ⟨Nat.lt_succ_of_lt (P.input.old.past e), P.input.old.support e⟩

/-- A past vertex without an old arrow cannot acquire an outgoing one. -/
theorem capacity_mono (P : Move p Z t F T) (x : V) :
    capacity p t F x ≤ capacity p (t + 1) P.next x := by
  unfold capacity
  by_cases h : p x < t ∧ ¬Tail F x
  · have no : ¬Tail P.next x := by
      rintro ⟨y, k | k⟩
      · exact h.2 ⟨y, k.1⟩
      · rcases k.2.1 with eq | b
        · exact h.1.ne eq
        · exact h.2 (P.donor b.2)
    rw [if_pos h, if_pos (And.intro (Nat.lt_succ_of_lt h.1) no)]
  · rw [if_neg h]
    split <;> decide

/-- A donor receiving a new incoming arrow has no replacement outgoing arrow.
The matching property excludes a second new incident arrow. -/
theorem release (hx : x ∈ P.B) (e : P.added y x) :
    capacity p t F x < capacity p (t + 1) P.next x := by
  have no : ¬Tail P.next x := by
    rintro ⟨z, k | k⟩
    · exact k.2 hx
    · have eq := P.input.edges.uniq k.1 (P.input.edges.symm e.1)
      subst z
      exact P.added_asymm k e
  have past := P.donor_past hx
  unfold capacity
  rw [if_neg (fun k => k.2 (P.donor hx)),
      if_pos (And.intro (Nat.lt_succ_of_lt past) no)]
  decide

/-- At a full new head, the mate test is true in both cases. The conflict
case is fixed by m, and a removed residual edge points from a donor. -/
theorem full_head (e : P.added y x)
    (full : (incoming F x).ncard = capacity p t F x) : x ∈ P.A ∨ x ∈ P.B := by
  have h : p x ≠ t ∧ (P.m x = x ∨ P.m x ∈ P.B) := by
    rcases e.2.1 with eq | b
    · have nx : p x ≠ t := fun k => P.input.proper e.1 (eq.trans k.symm)
      refine ⟨nx, .inl ?_⟩
      by_contra ne
      have m := (P.mate x (P.m x)).mpr ⟨rfl, Ne.symm ne⟩
      have same := P.input.edges.uniq m.1 (P.input.edges.symm e.1)
      exact m.2.2 ((congrArg p same).trans eq)
    · have ny := (P.donor_past b.2).ne
      have move := ((P.mate x y).mp ⟨P.input.edges.symm e.1, b.1, ny⟩).1
      exact ⟨b.1, .inr (move.symm ▸ b.2)⟩
  by_cases b : x ∈ P.B
  · exact .inr b
  · exact .inl ((P.rule x ⟨full, h.1, y, P.input.edges.symm e.1⟩).mpr ⟨b, h.2⟩)

/-- The retained incoming arrows form a strict subset at an active row. -/
theorem gain_room (a : x ∈ P.A) :
    (incoming P.remain x).ncard < (incoming F x).ncard := by
  refine Set.ncard_lt_ncard ?_
  refine ⟨fun _ h => h.1, fun sub => ?_⟩
  have h : P.remain (P.f x) x := sub (P.give x a)
  exact h.2 ⟨x, a, rfl⟩

theorem next_bound (P : Move p Z t F T) (x : V) :
    (incoming P.next x).ncard ≤ capacity p (t + 1) P.next x := by
  have old := P.input.old.bound x
  have mono := P.capacity_mono x
  have sub : incoming P.remain x ⊆ incoming F x := fun _ h => h.1
  have le := Set.ncard_le_ncard sub
  by_cases gain : ∃ y, P.added y x
  · obtain ⟨y, e⟩ := gain
    have one : (incoming P.added x).ncard ≤ 1 := by
      apply Set.ncard_le_one_iff_subsingleton.mpr
      intro i hi j hj
      exact P.input.edges.uniq (P.input.edges.symm hi.1) (P.input.edges.symm hj.1)
    have union : (incoming P.next x).ncard ≤
        (incoming P.remain x).ncard + (incoming P.added x).ncard :=
      Set.ncard_union_le _ _
    rcases old.eq_or_lt with full | lt
    · rcases P.full_head e full with a | b
      · have := P.gain_room a
        omega
      · have := P.release b e
        omega
    · omega
  · have sub' : incoming P.next x ⊆ incoming P.remain x :=
      fun y h => Or.resolve_right h (fun k => gain ⟨y, k⟩)
    exact (Set.ncard_le_ncard sub').trans (le.trans (old.trans mono))

theorem controlled (P : Move p Z t F T) : Controlled p Z (t + 1) P.next :=
  ⟨fun _ _ => P.next_asymm, fun _ _ _ => P.next_out, fun _ _ h => (P.next_tail h).1,
   fun _ _ h => (P.next_tail h).2, P.next_bound⟩

end Move
end Xu.Uyar.Construction
