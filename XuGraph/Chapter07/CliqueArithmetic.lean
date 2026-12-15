import XuGraph.Chapter07.CliqueActions
import Mathlib.Algebra.Field.MinimalAxioms

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

structure Rules (q : ℕ) where
  plus : Fin q → Fin q → Fin q
  times : Fin q → Fin q → Fin q
  neg : Fin q → Fin q
  inverse : Fin q → Fin q

namespace Rules
variable {q : ℕ} [NeZero q] (t : Rules q)

def Valid : Prop :=
  (∀ i j k, t.plus (t.plus i j) k = t.plus i (t.plus j k)) ∧
  (∀ i, t.plus 0 i = i) ∧ (∀ i, t.plus (t.neg i) i = 0) ∧
  (∀ i j k, t.times (t.times i j) k = t.times i (t.times j k)) ∧
  (∀ i j, t.times i j = t.times j i) ∧
  (∀ i, t.times 1 i = i) ∧
  (∀ i, i ≠ 0 → t.times i (t.inverse i) = 1) ∧ t.inverse 0 = 0 ∧
  (∀ i j k, t.times i (t.plus j k) = t.plus (t.times i j) (t.times i k)) ∧
  (0 : Fin q) ≠ 1

instance : Decidable t.Valid := by unfold Valid; infer_instance

abbrev field (h : t.Valid) : Field (Fin q) :=
  @Field.ofMinimalAxioms (Fin q) ⟨t.plus⟩ ⟨t.times⟩ ⟨t.neg⟩ ⟨t.inverse⟩ _ _
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 ⟨0,1,h.2.2.2.2.2.2.2.2.2⟩

def image (p : Dart (Fin q)) (z : Fin q) :=
  t.plus p.base (t.times (t.plus p.tip (t.neg p.base)) z)

theorem image_action (h : t.Valid) (p : Dart (Fin q)) (z : Fin q) :
    t.image p z = @Coordinates.action _ (t.field h) (@Coordinates.label _ (t.field h) p) z := rfl

theorem bijective (h : t.Valid) (p : Dart (Fin q)) : Function.Bijective (t.image p) :=
  @Coordinates.permutes _ (t.field h) p

def list : List (List (List ℕ)) :=
  (List.finRange q).map fun x => (List.finRange q).map fun y =>
    if e : x = y then [] else (List.finRange q).map fun z => (t.image ⟨x,y,e⟩ z).val

omit [NeZero q] in
theorem lookup (p : Dart (Fin q)) (z : Fin q) :
    ((t.list[p.base.val]?).bind (·[p.tip.val]?)).bind (·[z.val]?) =
      some (t.image p z).val := by
  obtain ⟨x,y,h⟩ := p
  simp [list,h,x.isLt,y.isLt,z.isLt]

end Rules

end Double

end Replacement

end
end Xu
