-- Adapted from Ali Uyar, doi:10.5281/zenodo.25112355, under Apache-2.0.
-- Modified by the XuGraph project for Lean 4.29.0, with new imports and namespaces.
import XuGraph.Chapter06.Uyar.Phase

/-!
# Induction over the original colors

The original edge coloring c and the current coloring g are symmetric
matrices. Only entries on graph edges matter, and values on blanks are
ignored. At time t a nonblank edge has a color below t exactly when its
original color was below t.
-/

namespace Xu.Uyar.Construction
open scoped Classical

variable {V : Type*}

structure Inputs (G : SimpleGraph V) (p : V → ℕ) (c : V → V → ℕ) (Z : Set V) : Prop where
  vertex : ∀ ⦃x y⦄, G.Adj x y → p x ≠ p y
  symm : ∀ x y, c x y = c y x
  edge : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → c x y = c x z → y = z
  conflict : ∀ ⦃x y⦄, G.Adj x y → p x = c x y → x ∈ Z

structure Stage (G : SimpleGraph V) (p : V → ℕ) (c : V → V → ℕ) (Z : Set V)
    (t : ℕ) (F : V → V → Prop) (g : V → V → ℕ) : Prop where
  control : Controlled p Z t F
  present : ∀ ⦃x y⦄, F x y → G.Adj x y ∧ c x y < t
  symm : ∀ x y, g x y = g y x
  future : ∀ ⦃x y⦄, G.Adj x y → t ≤ c x y → g x y = c x y
  stable : ∀ ⦃x y⦄, G.Adj x y → x ∉ Z → y ∉ Z → g x y = c x y
  valid : ∀ ⦃x y⦄, G.Adj x y → ¬Blank F x y → c x y < t → g x y < t ∧ g x y ≠ p x
  proper : ∀ ⦃x y z⦄, G.Adj x y → G.Adj x z → ¬Blank F x y → ¬Blank F x z →
    g x y = g x z → y = z

def layer (G : SimpleGraph V) (c : V → V → ℕ) (t : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ c x y = t

variable {G : SimpleGraph V} {p : V → ℕ} {c : V → V → ℕ} {Z : Set V}
    {t : ℕ} {F : V → V → Prop} {g : V → V → ℕ}

theorem Inputs.start (I : Inputs G p c Z) :
    Stage G p c Z 0 (fun _ _ => False) c := by
  refine ⟨?_, fun _ _ h => h.elim, I.symm, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ a b _ _ => I.edge a b⟩
  refine ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ h => h.elim,
    fun _ _ h => h.elim, fun x => ?_⟩
  simp [incoming]

theorem Stage.batch (S : Stage G p c Z t F g) (I : Inputs G p c Z) :
    Batch p Z t F (layer G c t) := by
  refine ⟨S.control, ?_, fun _ _ h k => (S.present h).2.ne k.2,
    fun _ _ h => I.vertex h.1, fun _ _ h e => I.conflict h.1 (e.trans h.2.symm)⟩
  exact ⟨fun x y h => ⟨h.1.symm, (I.symm y x).trans h.2⟩, fun _ _ h => h.1.ne,
    fun _ _ _ h k => I.edge h.1 k.1 (h.2.trans k.2.symm)⟩

namespace Stage
variable [Fintype V] (S : Stage G p c Z t F g)
    (P : Move p Z t F (layer G c t)) {x y : V}

include S in
theorem other (h : G.Adj x y) (k : ¬Blank P.next x y) (no : ¬P.paint x y) :
    ¬Blank F x y ∧ g x y ≠ t := by
  have sep : ¬(Blank F x y ∨ layer G c t x y) := fun e => (P.cover e).elim k no
  have old := fun b => sep (.inl b)
  refine ⟨old, ?_⟩
  rcases lt_or_ge (c x y) t with lt | ge
  · exact (S.valid h old lt).1.ne
  · rw [S.future h ge]
    exact fun eq => sep (.inr ⟨h, eq⟩)

include S in
theorem step (I : Inputs G p c Z) :
    Stage G p c Z (t + 1) P.next (fun a b => if P.paint a b then t else g a b) := by
  refine ⟨P.controlled, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y e
    rcases P.next_sub e with h | h
    · exact ⟨(S.present h).1, Nat.lt_succ_of_lt (S.present h).2⟩
    · exact ⟨h.1, Nat.lt_succ_of_le h.2.le⟩
  · intro x y
    have sym : P.paint x y ↔ P.paint y x :=
      ⟨fun h => P.paint_matching.symm h, fun h => P.paint_matching.symm h⟩
    simp only [sym, S.symm x y]
  · intro x y h le
    split
    next k =>
      rcases P.paint_sub k with (e | e) | e
      · have := (S.present e).2
        omega
      · have lt := (S.present e).2
        rw [I.symm] at lt
        omega
      · exact e.2.symm
    next => exact S.future h (Nat.le_of_succ_le le)
  · intro x y h nx ny
    split
    next k =>
      rcases P.paint_sub k with (e | e) | e
      · exact (nx (S.control.support e)).elim
      · exact (ny (S.control.support e)).elim
      · exact e.2.symm
    next => exact S.stable h nx ny
  · intro x y h k lt
    split
    next a => exact ⟨Nat.lt_succ_self _, (P.paint_safe a).symm⟩
    next no =>
      have old := S.other P h k no
      have ne : c x y ≠ t := fun eq => old.2 ((S.future h eq.ge).trans eq)
      obtain ⟨l, n⟩ := S.valid h old.1 (by omega)
      exact ⟨Nat.lt_succ_of_lt l, n⟩
  · intro x y z h i k j eq
    split at eq <;> split at eq
    next a b => exact P.paint_matching.uniq a b
    next _ b => exact ((S.other P i j b).2 eq.symm).elim
    next a _ => exact ((S.other P h k a).2 eq).elim
    next a b => exact S.proper h i (S.other P h k a).1 (S.other P i j b).1 eq

end Stage

/-- Process the layers in order. At every step the next layer is the original
matching, because an old blank can only have come from an earlier layer. -/
theorem Inputs.process [Fintype V] (I : Inputs G p c Z) (t : ℕ) :
    ∃ F g, Stage G p c Z t F g := by
  induction t with
  | zero => exact ⟨_, _, I.start⟩
  | succ t ih =>
    obtain ⟨F, g, S⟩ := ih
    obtain ⟨P⟩ := (S.batch I).plan
    exact ⟨_, _, S.step P I⟩

end Xu.Uyar.Construction
