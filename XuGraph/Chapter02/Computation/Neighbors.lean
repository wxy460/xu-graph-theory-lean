import XuGraph.Chapter02.Computation.Address

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}
namespace Lanes
open Xu.Decision

variable {x y : A → Address} {L : Literals A}

structure Located (Γ : Context A) (x : A → Address) : Prop where
  tag : Num Γ (fun a => (x a).tag)
  line : Num Γ (fun a => (x a).line)
  col : Num Γ (fun a => (x a).col)

theorem Located.const (z : Address) : Located Γ (fun _ => z) := ⟨.const _,.const _,.const _⟩

theorem Located.ite (t : Test Γ P) [DecidablePred P] (hx : Located Γ x) (hy : Located Γ y) :
    Located Γ (fun a => if P a then x a else y a) :=
  ⟨(t.choose hx.tag hy.tag).eq (by intro a;split <;> rfl),
    (t.choose hx.line hy.line).eq (by intro a;split <;> rfl),
    (t.choose hx.col hy.col).eq (by intro a;split <;> rfl)⟩

theorem located {z : A → ℕ} (n : Num Γ u) (m : Num Γ v) (i : Num Γ z) :
    Located Γ (fun a => decode (u a) (v a) (z a)) := by
  have l := i.sub n
  have t := l.sub m.succ
  have d := t.div (.const 3)
  apply Located.ite (i.lt n)
  · exact ⟨.const _,.const _,i⟩
  apply Located.ite (l.lt m.succ)
  · exact ⟨.const _,l,.const _⟩
  exact ⟨t.mod (.const 3),d.div n.succ,d.mod n.succ⟩

theorem Located.endPoint (h : Located Γ x) (n : Num Γ u) :
    Test Γ (fun a => Lanes.endPoint (u a) (x a)) :=
  ((h.tag.equal (.const 0)).and (h.col.equal (.const 0))).or
    ((h.tag.equal (.const 2)).and (h.col.equal n))

theorem Located.row (h : Located Γ x) (k : Located Γ y) :
    Test Γ (fun a => inRow (x a) (y a)) :=
  ((h.tag.equal (.const 1)).and (((k.tag.equal (.const 0)).or
    (k.tag.equal (.const 2))).and (k.col.equal h.col))).or ((h.tag.equal (.const 2)).and
    ((k.tag.equal (.const 0)).and (h.col.succ.equal k.col)))

theorem Located.visit (h : Located Γ x) (k : Located Γ y) (a : Num Γ Γ.size)
    (q : Query Γ L) (m : Num Γ v) (b : Bool) :
    Test Γ (fun z => Lanes.visit (v z) (L z) (x z) (y z) b) := by
  have e : Lift Γ Γ id := ⟨fun _ => rfl,id,by intros;rfl⟩
  exact (k.tag.equal (.const 4)).and ((h.line.lt m).and
    (((h.tag.equal (.const 2)).and ((h.col.equal k.col).and (q e a k.col h.line b))).or
      ((h.tag.equal (.const 0)).and ((h.col.equal k.col.succ).and (q e a k.col h.line (!b))))))

theorem Located.neighbor (h : Located Γ x) (k : Located Γ y) (a : Num Γ Γ.size)
    (q : Query Γ L) (n : Num Γ u) (m : Num Γ v) :
    Test Γ (fun z => Lanes.neighbor (u z) (v z) (L z) (x z) (y z)) :=
  ((h.tag.equal (.const 3)).and ((k.endPoint n).and (k.line.equal h.line))).or
    (((k.tag.equal (.const 3)).and ((h.endPoint n).and (k.line.equal (m.succ.forwardOf h.line)))).or
      (((k.line.equal h.line).and ((h.row k).or (k.row h))).or
        ((h.visit k a q m true).or (k.visit h a q m false))))

theorem arc_time {i j : A → ℕ} (a : Num Γ Γ.size) (q : Query Γ L)
    (n : Num Γ u) (m : Num Γ v) (r : Num Γ i) (s : Num Γ j) :
    Test Γ (fun z => arcAt (u z) (v z) (L z) (i z) (j z)) :=
  (located n m r).neighbor (located n m s) a q n m

theorem total_num (n : Num Γ u) (m : Num Γ v) :
    Num Γ (fun x => total (u x) (v x)) :=
  n.add (m.succ.add ((m.succ.mul n.succ).mul (.const 3)))

end Lanes

end

end Xu.Complexity.Stack
