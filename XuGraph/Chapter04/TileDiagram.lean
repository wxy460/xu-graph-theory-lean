import XuGraph.Chapter04.TileBalance
import XuGraph.Chapter04.TileAssembly
import XuGraph.Chapter04.TileCertificate

namespace Xu.Tiling
open Finset
variable {E V : Type*} [Fintype E]
noncomputable section

namespace Squared.Wiring
variable {R : Squared E} (L : R.Wiring V)

def Exact := ∀ p q, L.label p = L.label q → R.lineOf p = R.lineOf q

def lineEquiv (h : L.Exact) : R.Line ≃ V :=
  let f : R.Line → V := Quotient.lift L.label (by
    intro p q e
    change Relation.EqvGen R.Meets p q at e
    induction e with
    | rel p q a => exact L.agree p q a
    | refl => rfl
    | symm _ _ _ a => exact a.symm
    | trans _ _ _ _ _ a b => exact a.trans b)
  Equiv.ofBijective f ⟨by
    intro a b m
    obtain ⟨p,rfl⟩ := R.onto_line a
    obtain ⟨q,rfl⟩ := R.onto_line b
    exact h p q m, fun v => by
      obtain ⟨p,rfl⟩ := L.onto v
      exact ⟨R.lineOf p,rfl⟩⟩

def iso (h : L.Exact) : R.horizontal.graph.Iso L.graph :=
  ⟨L.lineEquiv h,Equiv.refl _,fun _ => rfl⟩

def augmentedIso (h : L.Exact) : R.horizontal.augmented.Iso L.augmented :=
  ⟨L.lineEquiv h,Equiv.refl _,fun _ => rfl⟩

end Squared.Wiring

namespace Diagram
variable (p : E → Piece) (h w : ℕ)

def left : Option E → ℕ
  | none => 0
  | some i => (p i).x

def right (w : ℕ) : Option E → ℕ
  | none => w
  | some i => (p i).r

def row (h : ℕ) : Port E → ℕ
  | (none,false) => 0
  | (none,true) => h
  | (some i,false) => (p i).y
  | (some i,true) => (p i).b

def label (D : DGraph V E) (x y : V) : Port E → V
  | (none,false) => x
  | (none,true) => y
  | (some i,false) => D.tail i
  | (some i,true) => D.head i

def Touch (w : ℕ) (a b : Port E) :=
  left p a.1 ≤ right p w b.1 ∧ left p b.1 ≤ right p w a.1

def Record (w h : ℕ) (D : DGraph V E) (x y : V) (z : V → ℕ) :=
  (∀ v, ∃ a, label D x y a = v) ∧ (∀ u v, z u = z v → u = v) ∧
  (∀ a, z (label D x y a) = row p h a) ∧
  ∀ a b, label D x y a = label D x y b →
    ∃ j, label D x y j = label D x y a ∧ Touch p w a j ∧ Touch p w b j

variable {p w h} {D : DGraph V E} {x y : V} {z : V → ℕ}
  {n : 2 ≤ Fintype.card E} {c : Certificate p w h}

theorem row_cast (n : 2 ≤ Fintype.card E) (c : Certificate p w h) (a : Port E) :
    (fromGrid p w h n c).ordinate a = (row p h a : ℝ) := by
  obtain ⟨_|i,_|_⟩ := a
  · exact Nat.cast_zero.symm
  · rfl
  · rfl
  exact (p i).bottom

theorem left_cast (n : 2 ≤ Fintype.card E) (c : Certificate p w h) (a : Option E) :
    (fromGrid p w h n c).startX a = (left p a : ℝ) := by
  cases a
  · exact Nat.cast_zero.symm
  rfl

theorem right_cast (n : 2 ≤ Fintype.card E) (c : Certificate p w h) (a : Option E) :
    (fromGrid p w h n c).endX a = (right p w a : ℝ) := by
  cases a with
  | none => rfl
  | some i => exact (p i).right

def wiring (n : 2 ≤ Fintype.card E) (c : Certificate p w h) (t : Record p w h D x y z) :
    (fromGrid p w h n c).Wiring V where
  label := label D x y
  y v := z v
  ordinate a := by rw [t.2.2.1 a,row_cast]
  agree a b m := by
    apply t.2.1
    rw [t.2.2.1,t.2.2.1]
    have e := m.1
    rw [row_cast,row_cast] at e
    exact Nat.cast_injective (R := ℝ) e
  onto := t.1

theorem faithful (n : 2 ≤ Fintype.card E) (c : Certificate p w h) (t : Record p w h D x y z) :
    (wiring n c t).Exact := by
  have line (a b : Port E) (e : label D x y b = label D x y a) (m : Touch p w a b) :
      (fromGrid p w h n c).lineOf a = (fromGrid p w h n c).lineOf b := by
    apply Quotient.sound
    apply Relation.EqvGen.rel
    unfold Squared.Meets
    rw [row_cast,row_cast,← t.2.2.1,← t.2.2.1,e,left_cast,left_cast,right_cast,right_cast]
    exact ⟨rfl,Nat.cast_le.mpr m.1,Nat.cast_le.mpr m.2⟩
  intro a b h
  obtain ⟨j,e,l,r⟩ := t.2.2.2 a b h
  exact (line a j e l).trans (line b j (e.trans h) r).symm

end Diagram
end
end Xu.Tiling
