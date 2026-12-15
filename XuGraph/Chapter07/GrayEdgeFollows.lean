import XuGraph.Chapter07.GrayEdgeSteps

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

namespace Layout.Good
variable [Finite V] [Finite W] (l : P.Good C) (r) (d : Paired R p q)
  (h : Board R) (o : Odd (Nat.card K))

include h o in
theorem touch (s : Bool) (i : I) (g : K) (t : Bool) :
    Joint s (l.cover r d (i,g)) (l.cover r d (P.moves (P.edgeKey r) s (i,g) t)) := by
  have v := l.2.2 s i
  cases w : (P.letter i).seat s with
  | none =>
    rw [l.stuck w]
    have b := r.tip_turn d h o (l.1 i) w
    cases s
    · change Turning p _ _ at b
      change p g _ = p (g * spinBy (P.edgeKey r i) t) _
      simp only [map_mul,Equiv.Perm.mul_apply,edgeKey,b.hold]
    change Turning q _ _ at b
    change q g _ = q (g * spinBy (P.edgeKey r i) t) _
    simp only [map_mul,Equiv.Perm.mul_apply,edgeKey,b.hold]
  | some a =>
    rw [w] at v
    have u := (v.2 t).1
    cases s
    · change p g (r.src _) = p (g * P.gain (P.edgeKey r) false i t) (r.src _)
      simp only [gain,changeBy,w,reduceCtorEq,if_false,Bool.false_eq_true,mul_one]
      exact congrArg (p g) (r.src_eq w u)
    change q g (r.dst _) = q (g * P.gain (P.edgeKey r) true i t) (r.dst _)
    rw [map_mul,Equiv.Perm.mul_apply]
    simp only [gain,changeBy,w,reduceCtorEq,if_false,if_true]
    exact congrArg (q g) (r.dst_eq w u)

include l h o d in
theorem different (s : Bool) (i : I) (g : K) :
    (∀ t, P.moves (P.edgeKey r) s (i,g) t ≠ (i,g)) ∧
    P.moves (P.edgeKey r) s (i,g) false ≠ P.moves (P.edgeKey r) s (i,g) true := by
  have v := l.2.2 s i
  cases w : (P.letter i).seat s with
  | none =>
    have b := r.tip_turn d h o (l.1 i) w
    have z : P.edgeKey r i ≠ 1 ∧ (P.edgeKey r i)^3 = 1 := by
      split at b <;> exact ⟨b.ne,b.cube⟩
    constructor
    · intro t
      rw [l.stuck w]
      exact fun j => spinBy_ne z.1 t (mul_left_cancel ((Prod.mk.inj j).2.trans (mul_one g).symm))
    rw [l.stuck w,l.stuck w]
    exact fun j => spinBy_two z.1 z.2 (mul_left_cancel (Prod.mk.inj j).2)
  | some a =>
    rw [w] at v
    exact ⟨fun t j => (v.2 t).2 (Prod.mk.inj j).1,fun j => v.1 (Prod.mk.inj j).1⟩

include h o in
theorem follows : Follows (l.cover r d) (P.moves (P.edgeKey r)) := by
  have k := l.inj r d h o
  exact ⟨fun s i t => l.touch r d h o s i.1 i.2 t,
    fun s i t => k.ne ((l.different r d h o s i.1 i.2).1 t),
    fun s i => k.ne (l.different r d h o s i.1 i.2).2⟩

include l d h o in
theorem plays [Finite I] [Nonempty I] [Finite K] (a : Nat.card I * Nat.card K = Nat.card V * 3) :
    Plays R (P.moves (P.edgeKey r)) :=
  (l.follows r d h o).plays h ((Nat.card_prod _ _).trans a)

end Layout.Good

end Flags.Cubic

end
end Xu
