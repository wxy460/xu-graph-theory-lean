import XuGraph.Chapter07.GrayLiftSides
import Mathlib.Data.ZMod.Basic

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


abbrev Ledger (V : Type) (p : ℕ) := V × V → ZMod p
abbrev State (V : Type) (p : ℕ) := V × Ledger V p

def step (p : ℕ) (x y : V) : Ledger V p :=
  fun e => (if (x,y) = e then 1 else 0) - (if (y,x) = e then 1 else 0)

def follow (F : V → V → Prop) (p : ℕ) (a b : State V p) :=
  F a.1 b.1 ∧ b.2 = a.2 + step p a.1 b.1

theorem reverse (p : ℕ) (x y : V) : step p y x = -step p x y := by
  ext e
  simp [step]

theorem both (s : Symmetric F) (p : ℕ) : Symmetric (follow F p) := by
  intro a b h
  exact ⟨s h.1,by rw [h.2,reverse];abel⟩

abbrev Vertex (F : V → V → Prop) (o : V) (p : ℕ) := Part (follow F p) (o,0)
abbrev joins (F : V → V → Prop) (o : V) (p : ℕ) :=
  partRel (follow F p) ((o,0) : State V p)

def root (F : V → V → Prop) (o : V) (p : ℕ) : Vertex F o p := ⟨(o,0),.refl⟩

def base (a : Vertex F o p) := a.val.1
def tag (a : Vertex F o p) := a.val.2

theorem ext {a b : Vertex F o p} (i : base a = base b) (j : tag a = tag b) : a = b :=
  Subtype.ext (Prod.ext i j)

theorem link (a b : Vertex F o p) :
    joins F o p a b ↔ F (base a) (base b) ∧ tag b = tag a + step p (base a) (base b) := Iff.rfl

theorem symm (s : Symmetric F) (o : V) (p : ℕ) : Symmetric (joins F o p) :=
  fun _ _ h => both s p h

theorem connected (s : Symmetric F) (a b : Vertex F o p) :
    ReflTransGen (joins F o p) a b := by
  have h (v : State V p) (f : ReflTransGen (follow F p) (o,0) v) :
      ReflTransGen (joins F o p) (root F o p) ⟨v,f⟩ := by
    induction f with
    | refl => exact .refl
    | tail _ k ih => exact ih.tail k
  exact (ReflTransGen.symmetric (symm s _ _) (h _ a.property)).trans (h _ b.property)

def next (a : Vertex F o p) (y : V) (e : F (base a) y) : Vertex F o p :=
  ⟨(y,tag a + step p (base a) y),a.property.tail ⟨e,rfl⟩⟩

theorem onto (r : ∀ x y, ReflTransGen F x y) (o : V) (p : ℕ) :
    Function.Surjective (base (F := F) (o := o) (p := p)) := by
  intro y
  induction r o y with
  | refl => exact ⟨root F o p,rfl⟩
  | tail _ t ih =>
    obtain ⟨a,rfl⟩ := ih
    exact ⟨next a _ t,rfl⟩

def neighbors (a : Vertex F o p) :
    {b // joins F o p a b} ≃ {y // F (base a) y} where
  toFun b := ⟨base b.val,((link _ _).mp b.property).1⟩
  invFun y := ⟨next a y.val y.property,y.property,rfl⟩
  left_inv b := Subtype.ext (ext rfl ((link _ _).mp b.property).2.symm)
  right_inv _ := rfl

theorem degree (h : ∀ x, Nat.card {y // F x y} = 3) (a : Vertex F o p) :
    Nat.card {b // joins F o p a b} = 3 := (Nat.card_congr (neighbors a)).trans (h _)

end Lift

end Flags.Cubic

end
end Xu
