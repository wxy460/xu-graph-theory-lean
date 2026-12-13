import XuGraph.Chapter07.Relabeling
import XuGraph.Chapter04.VertexMenger

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

theorem UGraph.symmetric_group (G : UGraph V E) :
    G.pointGroup = G.symmetric.pointGroup := relGroup_congr fun _ _ => G.paired_arc.symm

theorem UGraph.complement_group (s : G.Simple) :
    G.pointGroup = (simpleRelation (G.toSimpleGraph s)).complement.pointGroup :=
  (simpleRelation (G.toSimpleGraph s)).complement_group

namespace DGraph
variable {D : DGraph V E}

theorem complement_group (s : D.Simple) :
    D.pointGroup = (D.asRelation s).complement.pointGroup := (D.asRelation s).complement_group

def completeGroupIso (t : D.Complete) : D.pointGroup ≃* Equiv.Perm V :=
  (MulEquiv.subgroupCongr ((full_group_iff D.Arc (D.asRelation t.1).irrefl).mpr
    (.inl t.2))).trans Subgroup.topEquiv

def noArcs : DGraph (Fin 2) Empty := ⟨inferInstance,Empty.elim⟩

theorem empty_exception :
    noArcs.Simple ∧ Nat.card noArcs.pointGroup = noArcs.order.factorial ∧ ¬noArcs.Complete := by
  have s : noArcs.Simple := ⟨fun e => (nomatch e),fun e => (nomatch e)⟩
  exact ⟨s,(full_card s).mpr (.inr (show IsEmpty Empty from inferInstance)),fun h =>
    Empty.elim (h.2 0 1 (by decide)).choose⟩

theorem orientation_exception :
    let D := singleArc false true
    D.underlying.IsOrientation D ∧ D.Simple ∧ D.underlying.Simple ∧
      Nat.card D.pointGroup = 1 ∧ Nat.card D.underlying.pointGroup = 2 ∧
      ¬ Nonempty (D.underlying.pointGroup ≃* D.pointGroup) := by
  intro D
  have t : ∀ x y, D.underlying.Adj x y ↔ x ≠ y := by
    rintro (_|_) (_|_) <;> simp [UGraph.Adj,underlying,tail,head,D,singleArc]
  have s : D.underlying.Simple :=
    ⟨fun _ => (by decide : ¬s(false,true).IsDiag),fun _ _ _ => Subsingleton.elim _ _⟩
  have c : D.underlying.Complete := ⟨s,fun x y => (t x y).mpr⟩
  have one : Nat.card D.pointGroup = 1 := by
    have zero (p : D.pointGroup) : p.val false = false ∧ p.val true = true := by
      obtain ⟨_,e⟩ := (p.property false true).mp ⟨(),rfl⟩
      exact Prod.mk.inj e.symm
    have eq (p : D.pointGroup) : p = 1 := by
      apply Subtype.ext
      exact Equiv.ext (by rintro (_|_);exact (zero p).1;exact (zero p).2)
    letI : Subsingleton D.pointGroup := ⟨fun a b => (eq a).trans (eq b).symm⟩
    exact Nat.card_unique
  have two : Nat.card D.underlying.pointGroup = 2 := (UGraph.full_card s).mpr (.inl c)
  exact ⟨rfl,⟨fun _ => Bool.false_ne_true,fun _ _ _ => Subsingleton.elim _ _⟩,s,
    one,two,fun ⟨i⟩ => by have := Nat.card_congr i.toEquiv;omega⟩

end DGraph

end
end Xu
