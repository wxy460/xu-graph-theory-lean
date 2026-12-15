import XuGraph.Chapter07.GrayNormalizeRows

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}

inductive Kind
  | locked | extra | twin | branch
  deriving DecidableEq, Repr

def Letter.kind (t : Places m n) (e : Letter m n) : Kind :=
  if e.chosen t then .locked else if e.second then .twin else if e.core then .extra else .branch

def Kind.allows (a : K) : Kind → Prop
  | .locked => a = 1
  | .extra => True
  | .twin => a ≠ 1
  | .branch => a ≠ 1 ∧ a^3 = 1

theorem Supply.allows [Finite V] [Finite W] (r : Supply R p q x₀ y₀ C)
    (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K)) {t : Places m n}
    (b : ∀ z ∈ t, R (x₀ z.1) (y₀ z.2)) (l : Legal C e) :
    (e.kind t).allows (r.pitch e) := by
  unfold Letter.kind
  split
  · exact r.chosen b ‹_›
  split
  · exact r.second_ne l ‹_›
  split
  · trivial
  exact r.pitch_spec d h o l (by simpa using ‹¬e.core = true›)

structure Wiring (I : Type) (m n : ℕ) extends Layout I m n where
  tree : Places m n

namespace Wiring

def code (w : Wiring I m n) (i : I) := (w.letter i).kind w.tree

def Sound (w : Wiring I m n) (C : Fin m → Fin n → ℕ) :=
  w.toLayout.Good C ∧ leafOrder C w.tree = true

def Admits (w : Wiring I m n) (f : I → K) := ∀ i, (w.code i).allows (f i)

def Realized (R : V → W → Prop) (w : Wiring I m n) (K : Type) [Group K] :=
  ∃ f : I → K, w.Admits f ∧ Plays R (w.moves f)

theorem realize [Finite V] [Finite W] [Finite K] [Finite I] [Nonempty I]
    {w : Wiring I m n} (z : w.Sound C) (a : Fits R p q C) (d : Paired R p q) (h : Board R)
    (o : Odd (Nat.card K)) (v : Nat.card I * Nat.card K = Nat.card V * 3) :
    Realized R w K := by
  obtain ⟨x,y,b,t⟩ := a.normalize d z.2
  obtain ⟨r⟩ := b.supply d h
  exact ⟨_,fun i => r.allows d h o t (z.1.1 i),z.1.plays r d h o v⟩

end Wiring

def localRule (P : Layout I m n) (s : Bool) (i : I) :=
  (∀ t, (P.letter (P.along s i t)).seat s = (P.letter i).seat s) ∧
  (if (P.letter i).seat s = none then ∀ t, P.along s i t = i else
    P.along s i false ≠ P.along s i true ∧ ∀ t, P.along s i t ≠ i)

theorem Wiring.sound {w : Wiring I m n} (C : Fin m → Fin n → ℕ)
    (b : (∀ i, Legal C (w.letter i)) ∧ (∀ i j, w.letter i = w.letter j → i = j) ∧
      (∀ s i, localRule w.toLayout s i) ∧ leafOrder C w.tree = true) : w.Sound C := by
  refine ⟨⟨b.1,b.2.1,fun s i => ?_⟩,b.2.2.2⟩
  have v := b.2.2.1 s i
  unfold localRule at v
  cases t : (w.letter i).seat s with
  | none =>
    rw [t,if_pos rfl] at v
    exact v.2
  | some a =>
    rw [t,if_neg (by simp)] at v
    exact ⟨v.2.1,fun k => ⟨v.1 k,v.2.2 k⟩⟩

end Flags.Cubic

end
end Xu
