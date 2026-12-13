import XuGraph.Chapter07.PointGroup
import XuGraph.Chapter01.SelfComplement
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Subgroup.Finite

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace LooplessRel
variable (R : LooplessRel V)

theorem ext_adj {P Q : LooplessRel V} (h : ∀ x y, P.adj x y ↔ Q.adj x y) : P = Q := by
  have t : P.adj = Q.adj := funext fun x => funext fun y => propext (h x y)
  cases P;cases Q
  cases t
  rfl

def rename (p : Equiv.Perm V) (Q : LooplessRel V) : LooplessRel V :=
  ⟨fun x y => Q.adj (p.symm x) (p.symm y),fun _ => Q.irrefl _⟩

scoped instance relabelAction : MulAction (Equiv.Perm V) (LooplessRel V) where
  smul := rename
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem rename_iff (p : Equiv.Perm V) (Q : LooplessRel V) :
    p • R = Q ↔ R.IsIso Q p := by
  constructor
  · rintro rfl x y
    change R.adj x y ↔ R.adj (p.symm (p x)) (p.symm (p y))
    simp
  intro h
  apply ext_adj
  intro x y
  change R.adj (p.symm x) (p.symm y) ↔ _
  simpa using h (p.symm x) (p.symm y)

def copies := {Q : LooplessRel V | R.Isomorphic Q}

theorem copies_eq : R.copies = MulAction.orbit (Equiv.Perm V) R := by
  ext Q
  exact exists_congr fun p => (R.rename_iff p Q).symm

theorem stabilizer_eq : MulAction.stabilizer (Equiv.Perm V) R = R.pointGroup := by
  ext p
  exact R.rename_iff p R

theorem orbit_card [Fintype V] :
    R.copies.ncard * Nat.card R.pointGroup = (Fintype.card V).factorial := by
  have eq := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (Equiv.Perm V) R)
  rw [Nat.card_prod,← R.copies_eq,R.stabilizer_eq,Nat.card_coe_set_eq,
    Nat.card_eq_fintype_card (α := Equiv.Perm V),Fintype.card_perm] at eq
  exact eq

theorem labelled_count [Fintype V] :
    R.copies.ncard = (Fintype.card V).factorial / Nat.card R.pointGroup := by
  rw [← orbit_card,Nat.mul_div_cancel _ Nat.card_pos]

theorem other_copies [Fintype V] :
    (R.copies \ {R}).ncard = (Fintype.card V).factorial / Nat.card R.pointGroup - 1 := by
  have self : R ∈ R.copies := ⟨Equiv.refl _,fun _ _ => Iff.rfl⟩
  rw [Set.ncard_diff_singleton_of_mem self,labelled_count]

theorem other_ne [Fintype V] :
    (R.copies \ {R}).ncard ≠ (Fintype.card V).factorial / Nat.card R.pointGroup := by
  have pos : 0 < R.copies.ncard := by
    by_contra! h
    have e := orbit_card R
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at e
    exact (Nat.factorial_pos _).ne e
  rw [other_copies,← labelled_count]
  omega

end LooplessRel

theorem pair_perm {u v : V} (a : x ≠ y) (b : u ≠ v) :
    ∃ p : Equiv.Perm V, p x = u ∧ p y = v := by
  let q := Equiv.swap x u
  have s : q x = u := Equiv.swap_apply_left _ _
  have i : u ≠ q y := s ▸ q.injective.ne a
  refine ⟨Equiv.swap (q y) v * q,?_,Equiv.swap_apply_left _ _⟩
  rw [Equiv.Perm.mul_apply,s,Equiv.swap_apply_of_ne_of_ne i b]

theorem full_group_iff (R : V → V → Prop) (l : ∀ x, ¬R x x) :
    relGroup R = ⊤ ↔ (∀ x y, x ≠ y → R x y) ∨ ∀ x y, ¬R x y := by
  constructor
  · intro h
    by_cases t : ∃ x y, R x y
    · obtain ⟨u,v,r⟩ := t
      left
      intro x y f
      obtain ⟨p,hp,hq⟩ := pair_perm (show u ≠ v from fun e => l v (e ▸ r)) f
      have z : p ∈ relGroup R := h.symm ▸ Subgroup.mem_top p
      rw [← hp,← hq]
      exact (z u v).mp r
    exact .inr (by simpa using t)
  intro h
  apply top_unique
  intro p _
  apply relGroup_mem.mpr
  intro x y
  rcases h with h|h
  · by_cases e : x = y
    · subst y; exact iff_of_false (l _) (l _)
    exact iff_of_true (h x y e) (h _ _ (p.injective.ne e))
  exact iff_of_false (h _ _) (h _ _)

theorem full_card_iff [Fintype V] (R : V → V → Prop) (l : ∀ x, ¬R x x) :
    Nat.card (relGroup R) = (Fintype.card V).factorial ↔
      (∀ x y, x ≠ y → R x y) ∨ ∀ x y, ¬R x y := by
  rw [← full_group_iff R l,← Subgroup.card_eq_iff_eq_top,
    Nat.card_eq_fintype_card (α := Equiv.Perm V),Fintype.card_perm]

theorem DGraph.full_card [Fintype V] {D : DGraph V E} (s : D.Simple) :
    Nat.card D.pointGroup = D.order.factorial ↔ D.Complete ∨ D.Edgeless := by
  rw [pointGroup,order,full_card_iff D.Arc (D.asRelation s).irrefl]
  exact or_congr ⟨fun h => ⟨s,h⟩,fun h => h.2⟩
    ⟨fun h => ⟨fun e => h _ _ ⟨e,rfl⟩⟩,fun h _ _ ⟨e,_⟩ => h.false e⟩

theorem UGraph.full_card [Fintype V] (s : G.Simple) :
    Nat.card G.pointGroup = G.order.factorial ↔ G.Complete ∨ G.Edgeless := by
  rw [pointGroup,order,full_card_iff G.Adj (G.toSimpleGraph s).loopless.irrefl]
  refine or_congr ⟨fun h => ⟨s,h⟩,fun h => h.2⟩ ⟨fun h => ⟨fun e => ?_⟩,fun h _ _ he => ?_⟩
  · obtain ⟨⟨u,v⟩,r⟩ := Sym2.mk_surjective (G.ends e)
    exact h u v ⟨e,r.symm⟩
  exact h.false he.choose

end
end Xu
