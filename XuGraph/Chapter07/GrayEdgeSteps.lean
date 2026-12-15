import XuGraph.Chapter07.GrayLetterGains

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

def Letter.bias (e : Letter m n) (g : K) := if e.core then g else 1

def changeBy (s : Bool) (e f : Letter m n) (g u : K) (t : Bool) :=
  if e.seat s = none then spinBy g t else if s then e.bias g * (f.bias u)⁻¹ else 1

theorem Supply.src_eq (r : Supply R p q x₀ y₀ C) {a : ℕ} (l : e.seat false = some a)
    (k : f.seat false = some a) : r.src e = r.src f := by
  cases e <;> cases f <;> simp [Letter.seat] at l k
  all_goals exact congrArg x₀ (Fin.ext (l.trans k.symm))

theorem Supply.dst_eq (r : Supply R p q x₀ y₀ C) {a : ℕ} (l : e.seat true = some a)
    (k : f.seat true = some a) : r.dst e = q (e.bias (r.pitch e) * (f.bias (r.pitch f))⁻¹) (r.dst f) := by
  cases e <;> cases f <;> simp [Letter.seat] at l k
  all_goals
    have b := Fin.ext (l.trans k.symm)
    subst_vars
    simp [dst,Letter.bias,Letter.core,pitch]

structure Layout (I : Type) (m n : ℕ) where
  letter : I → Letter m n
  along : Bool → I → Bool → I

namespace Layout
variable {P : Layout I m n}

def Good (P : Layout I m n) (C : Fin m → Fin n → ℕ) :=
  (∀ i, Legal C (P.letter i)) ∧ (∀ i j, P.letter i = P.letter j → i = j) ∧
    ∀ s i, match (P.letter i).seat s with
      | none => ∀ t, P.along s i t = i
      | some a => P.along s i false ≠ P.along s i true ∧
        ∀ t, (P.letter (P.along s i t)).seat s = some a ∧ P.along s i t ≠ i

def gain (P : Layout I m n) (f : I → K) (s : Bool) (i : I) (t : Bool) : K :=
  changeBy s (P.letter i) (P.letter (P.along s i t)) (f i) (f (P.along s i t)) t

def moves (P : Layout I m n) (f : I → K) (s : Bool) (x : I × K) (t : Bool) : I × K :=
  (P.along s x.1 t,x.2 * P.gain f s x.1 t)

def edgeKey (P : Layout I m n) (r : Supply R p q x₀ y₀ C) (i : I) := r.pitch (P.letter i)

namespace Good

def cover (l : P.Good C) (r : Supply R p q x₀ y₀ C) (d : Paired R p q) (x : I × K) : Flag R :=
  r.mark d (l.1 x.1) x.2

theorem inj [Finite V] [Finite W] (l : P.Good C) (r : Supply R p q x₀ y₀ C)
    (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K)) :
    Function.Injective (l.cover r d) := by
  intro i j e
  obtain ⟨a,b⟩ := r.mark_eq d h o e
  exact Prod.ext (l.2.1 _ _ a) b

theorem stuck (l : P.Good C) {s : Bool} {i : I} (a : (P.letter i).seat s = none)
    (f : I → K) (g : K) (t : Bool) :
    P.moves f s (i,g) t = (i,g * spinBy (f i) t) := by
  have k := l.2.2 s i
  rw [a] at k
  simp [moves,gain,changeBy,a,k t]

end Good
end Layout

end Flags.Cubic

end
end Xu
