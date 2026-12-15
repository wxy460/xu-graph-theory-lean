import XuGraph.Chapter07.GrayComponent

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

def Dual (R : V → W → Prop) :=
  ∃ (p : V ≃ W) (q : W ≃ V), ∀ x y, R x y ↔ R (q y) (p x)

structure Board (R : V → W → Prop) : Prop where
  left : ∀ x, Nat.card {y // R x y} = 3
  right : ∀ y, Nat.card {x // R x y} = 3
  move : Transitive R
  linked : ∀ (f : V → Prop) (g : W → Prop),
    (∀ x y, R x y → (f x ↔ g y)) → ∀ x y, f x ↔ g y
  no : ¬ Dual R

def panel (F : V → V → Prop) (P : V → Prop) (x : Subtype P) (y : {u // ¬P u}) :=
  F x.val y.val

variable {P : V → Prop}

theorem panel_swap (h : Symmetric F) (c : ∀ ⦃x y⦄, F x y → (P x ↔ ¬P y))
    (d : Dual (panel F P)) (x : Subtype P) :
    ∃ y, ¬P y ∧ PointSimilar F x.val y := by
  obtain ⟨p,q,f⟩ := d
  let e := Equiv.sumCompl P
  let g := (Equiv.sumCongr p q).trans (Equiv.sumComm _ _)
  let t := e.symm.trans (g.trans e)
  have w : t ∈ relGroup F := by
    intro u v
    obtain ⟨i,rfl⟩ := e.surjective u
    obtain ⟨j,rfl⟩ := e.surjective v
    have l (a b : Subtype P) : ¬F a.val b.val := fun r => (c r).mp a.property b.property
    have r (a b : {u // ¬P u}) : ¬F a.val b.val := fun s => a.property ((c s).mpr b.property)
    change F (e i) (e j) ↔ F (t (e i)) (t (e j))
    simp only [t,Equiv.trans_apply,e.symm_apply_apply]
    rcases i with a|a <;> rcases j with b|b
    · exact iff_of_false (l _ _) (r (p a) (p b))
    · exact ⟨fun k => h ((f a b).mp k),fun k => (f a b).mpr (h k)⟩
    · exact ⟨fun k => (f b a).mp (h k),fun k => h ((f b a).mpr k)⟩
    exact iff_of_false (r _ _) (l (q a) (q b))
  refine ⟨_,(p x).property,⟨t,w⟩,?_⟩
  change t (e (.inl x)) = _
  simp only [t,Equiv.trans_apply,e.symm_apply_apply]
  rfl

theorem panel_linked (h : Linked F) (c : ∀ ⦃x y⦄, F x y → (P x ↔ ¬P y))
    (f : Subtype P → Prop) (g : {u // ¬P u} → Prop)
    (w : ∀ x y, panel F P x y → (f x ↔ g y))
    (x : Subtype P) (y : {u // ¬P u}) : f x ↔ g y := by
  let k : V → Prop := fun u => if t : P u then f ⟨u,t⟩ else g ⟨u,t⟩
  have i (z u : V) (b : F z u) : k z ↔ k u := by
    by_cases m : P z
    · have n := (c b).mp m
      simp only [k,dif_pos m,dif_neg n]
      exact w _ _ b
    have n := (c (h.symm b)).mpr m
    simp only [k,dif_neg m,dif_pos n]
    exact (w _ _ (h.symm b)).symm
  have l (z : V) (u : Relation.ReflTransGen F x.val z) : k x.val ↔ k z := by
    induction u with
    | refl => exact Iff.rfl
    | tail _ b ih => exact ih.trans (i _ _ b)
  simpa [k,x.property,y.property] using l _ (h.reach x.val y.val)

theorem panel_of (h : Linked F) (x : V) :
    Board (panel F (PointSimilar F x)) := by
  let P := PointSimilar F x
  have n : Nonempty {y // F x y} := Nat.card_pos_iff.mp (by rw [h.size];decide) |>.1
  obtain ⟨⟨y,e⟩⟩ := n
  have invariant (u : V) (p : relGroup F) : P (p.val u) ↔ P u :=
    ⟨fun w => w.trans (PointSimilar.symm ⟨p,rfl⟩),fun w => w.trans ⟨p,rfl⟩⟩
  have i : P x := PointSimilar.refl x
  have j : ¬P y := h.apart e
  have c : ∀ ⦃a b⦄, F a b → (P a ↔ ¬P b) := by
    intro a b r
    obtain ⟨p,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h.move e r
    · simp [invariant,i,j]
    simp [invariant,i,j]
  constructor
  · intro a
    let u : {b // panel F P a b} ≃ {v // F a.val v} :=
      ⟨fun b => ⟨_,b.property⟩,fun v => ⟨⟨_,(c v.property).mp a.property⟩,v.property⟩,
        fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr u).trans (h.size _)
  · intro b
    let u : {a // panel F P a b} ≃ {v // F b.val v} :=
      ⟨fun a => ⟨_,h.symm a.property⟩,fun v => ⟨⟨_,(c (h.symm v.property)).mpr b.property⟩,
        h.symm v.property⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr u).trans (h.size _)
  · intro a b u v l r
    obtain ⟨p,⟨k,m⟩|⟨k,_⟩⟩ := h.move (x := a.val) (y := b.val) (u := u.val) (v := v.val) l r
    · exact ⟨p.val.subtypePerm (fun z => invariant z p),
        p.val.subtypePerm (fun z => not_congr (invariant z p)),fun _ _ => p.property _ _,
        Subtype.ext k,Subtype.ext m⟩
    exact (v.property (k ▸ (invariant a.val p).mpr a.property)).elim
  · exact panel_linked h c
  intro d
  obtain ⟨_,m,k⟩ := panel_swap h.symm c d ⟨x,i⟩
  exact m k

end Flags.Cubic

end
end Xu
