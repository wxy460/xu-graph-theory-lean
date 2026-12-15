import XuGraph.Chapter07.GrayCopies

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

open Relation

def EdgeMotion (F : V → V → Prop) :=
  ∀ ⦃x y u v⦄, F x y → F u v →
    ∃ p : relGroup F, (p.val x = u ∧ p.val y = v) ∨ (p.val x = v ∧ p.val y = u)

structure CubicPair (F : V → V → Prop) : Prop where
  symm : Symmetric F
  size : ∀ x, Nat.card {y // F x y} = 3
  move : EdgeMotion F
  apart : ∀ ⦃x y⦄, F x y → ¬ PointSimilar F x y

structure Linked (F : V → V → Prop) : Prop extends CubicPair F where
  reach : ∀ x y, ReflTransGen F x y

theorem of_semisymmetric [Fintype V] [Fintype E] [DecidableEq V]
    (s : G.Simple) (r : G.Regular 3) (t : G.Semisymmetric) : CubicPair G.Adj := by
  refine ⟨fun _ _ => G.adj_symm,fun x => ?_,fun _ _ _ _ => t.2.1.map_pair,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    exact (UGraph.degree_eq_row s x).symm.trans (r x)
  intro x y a b
  have l := t.2.1.two_orbits (UGraph.regular_no_bare s r (by decide)) a
  rw [← orbit_eq.mpr b,Set.union_self] at l
  have all (u : V) : PointSimilar G.Adj x u := Set.eq_univ_iff_forall.mp l u
  exact t.2.2 (fun u v => (all u).symm.trans (all v))

abbrev Part (F : V → V → Prop) (x : V) := {y // ReflTransGen F x y}

def partRel (F : V → V → Prop) (x : V) (u v : Part F x) := F u.val v.val

theorem stays (h : Symmetric F) (p : relGroup F) (a : ReflTransGen F x u)
    (b : ReflTransGen F x (p.val u)) (z : V) :
    ReflTransGen F x (p.val z) ↔ ReflTransGen F x z := by
  constructor
  · intro r
    have i := (ReflTransGen.symmetric h b).trans r
    have k := i.lift p.val.symm (p := F) (fun _ _ => (p⁻¹).property _ _ |>.mp)
    exact a.trans (by simpa using k)
  exact fun r => b.trans (((ReflTransGen.symmetric h a).trans r).lift p.val
    fun _ _ => (p.property _ _).mp)

theorem restrict_motion (h : CubicPair F) (x : V) : EdgeMotion (partRel F x) := by
  intro a b c d i j
  obtain ⟨p,e⟩ := h.move (x := a.val) (y := b.val) (u := c.val) (v := d.val) i j
  have t : ReflTransGen F x (p.val a.val) := e.elim
    (fun f => f.1.symm ▸ c.property) (fun f => f.1.symm ▸ d.property)
  let q := p.val.subtypePerm (stays h.symm p a.property t)
  refine ⟨⟨q,fun u v => p.property _ _⟩,?_⟩
  rcases e with e|e
  · exact Or.inl ⟨Subtype.ext e.1,Subtype.ext e.2⟩
  exact Or.inr ⟨Subtype.ext e.1,Subtype.ext e.2⟩

theorem lift_motion (h : Symmetric F) {a b : Part F x} (g : PointSimilar (partRel F x) a b) :
    PointSimilar F a.val b.val := by
  obtain ⟨p,rfl⟩ := g
  let q := Equiv.Perm.ofSubtype p.val
  have i (z : V) (m : ReflTransGen F x z) : q z = (p.val ⟨z,m⟩).val :=
    Equiv.Perm.ofSubtype_apply_of_mem _ m
  have o (z : V) (m : ¬ReflTransGen F x z) : q z = z :=
    Equiv.Perm.ofSubtype_apply_of_not_mem _ m
  have ec {u v : V} (j : ReflTransGen F x u) (l : ¬ReflTransGen F x v) :
      ¬F u v := fun t => l (j.tail t)
  refine ⟨⟨q,?_⟩,i _ a.property⟩
  intro u v
  by_cases m : ReflTransGen F x u
  · rw [i _ m]
    by_cases n : ReflTransGen F x v
    · rw [i _ n]
      exact p.property ⟨u,m⟩ ⟨v,n⟩
    rw [o _ n]
    exact iff_of_false (ec m n) (ec (p.val ⟨u,m⟩).property n)
  rw [o _ m]
  by_cases n : ReflTransGen F x v
  · rw [i _ n]
    exact iff_of_false (fun t => ec n m (h t)) (fun t => ec (p.val ⟨v,n⟩).property m (h t))
  rw [o _ n]

theorem component (h : CubicPair F) (x : V) : Linked (partRel F x) := by
  have sym : Symmetric (partRel F x) := fun _ _ i => h.symm i
  refine ⟨⟨sym,fun u => ?_,restrict_motion h x,fun _ _ i t => h.apart i (lift_motion h.symm t)⟩,?_⟩
  · let e : {v // partRel F x u v} ≃ {v // F u.val v} :=
      ⟨fun v => ⟨v.val.val,v.property⟩,fun v => ⟨⟨v.val,u.property.tail v.property⟩,v.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr e).trans (h.size _)
  have walk (y : V) (r : ReflTransGen F x y) :
      ReflTransGen (partRel F x) ⟨x,.refl⟩ ⟨y,r⟩ := by
    induction r with
    | refl => exact .refl
    | tail _ i ih => exact ih.tail i
  exact fun a b => (ReflTransGen.symmetric sym (walk _ a.property)).trans (walk _ b.property)

end Flags.Cubic

end
end Xu
