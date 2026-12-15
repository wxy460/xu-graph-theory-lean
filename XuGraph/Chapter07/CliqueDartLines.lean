import XuGraph.Chapter07.CliqueDarts

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

variable [Fintype V] (big : 4 ≤ Fintype.card V)

include big in
theorem fourth (x y z : V) : ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
  by_contra! h
  have cover : univ ⊆ ({x,y,z} : Finset V) := by
    intro w _
    simp only [mem_insert,mem_singleton]
    by_cases a : w = x
    · exact .inl a
    by_cases b : w = y
    · exact .inr (.inl b)
    exact .inr (.inr (h w a b))
  have t := card_le_card cover
  rw [card_univ] at t
  have i := card_insert_le x ({y,z} : Finset V)
  have j := card_insert_le y ({z} : Finset V)
  rw [card_singleton] at j
  omega

omit [Fintype V] in
theorem no_common (p r : Dart V) : joined p r → ¬ joined (turn p) r := by
  rintro (⟨a,b⟩|e) (⟨c,d⟩|f)
  · exact p.ne (a.trans c.symm)
  · exact b f
  · exact d e
  exact diff _ (e.trans f.symm)

include big in
theorem detect (p q : Dart V) :
    p.base = q.base ↔ p = q ∨ (joined p q ∧ ∃ r, joined p r ∧ joined q r) := by
  constructor
  · intro h
    by_cases pq : p = q
    · exact .inl pq
    obtain ⟨w,l,i,j⟩ := fourth big p.base p.tip q.tip
    let r : Dart V := ⟨p.base,w,l.symm⟩
    exact .inr ⟨.inl ⟨h,pq⟩,r,.inl ⟨rfl,fun e => i (congrArg Dart.tip e.symm)⟩,
      .inl ⟨h.symm,fun e => j (congrArg Dart.tip e.symm)⟩⟩
  rintro (rfl|⟨⟨h,_⟩|rfl,r,i,j⟩)
  · rfl
  · exact h
  exact (no_common _ _ i j).elim

abbrev Symm (V : Type) := relGroup (joined (V := V))

include big in
theorem same_base (f : Symm V) (p q : Dart V) :
    (f.val p).base = (f.val q).base ↔ p.base = q.base := by
  rw [detect big,detect big,f.val.apply_eq_iff_eq,← f.property p q]
  apply or_congr_right
  apply and_congr_right
  intro _
  rw [f.val.surjective.exists]
  exact exists_congr fun r => and_congr (f.property p r).symm (f.property q r).symm

include big in
theorem sends_turn (f : Symm V) (p : Dart V) : f.val (turn p) = turn (f.val p) := by
  rcases (f.property p (turn p)).mp (.inr rfl) with h|h
  · exact (p.ne ((same_base big f p _).mp h.1)).elim
  exact h.symm

end Double

end Replacement

end
end Xu
