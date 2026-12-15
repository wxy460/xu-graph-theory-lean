import XuGraph.Chapter07.GrayLetterAction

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

structure Turning (p : K →* Equiv.Perm V) (x : V) (g : K) : Prop where
  ne : g ≠ 1
  cube : g ^ 3 = 1
  fix : p g x = x

def wheel (p : K →* Equiv.Perm V) (x : V) : K :=
  if u : ∃ t, Turning p x t then u.choose else 1

theorem Paired.turning [Finite V] [Finite W] (d : Paired R p q) (h : Board R)
    (o : Odd (Nat.card K)) (l : ¬Loose p x) (k : R x a) : Turning p x (wheel p x) := by
  obtain ⟨g,i,j⟩ := d.spin_orbit h o l k
  have u : ∃ t, Turning p x t := ⟨g,i,j.cube,j.fixed⟩
  rw [wheel,dif_pos u]
  exact u.choose_spec

def spinBy (g : K) (t : Bool) := if t then g⁻¹ else g

theorem Turning.hold (u : Turning p x g) (t : Bool) : p (spinBy g t) x = x := by
  cases t
  · exact u.fix
  simp only [spinBy,if_true,map_inv]
  exact (p g).symm_apply_eq.mpr u.fix.symm

theorem spinBy_ne (h : g ≠ 1) (t : Bool) : spinBy g t ≠ 1 := by
  cases t <;> simp [spinBy,h]

theorem spinBy_two (h : g ≠ 1) (c : g^3 = 1) : spinBy g false ≠ spinBy g true := by
  intro e
  change g = g⁻¹ at e
  rw [pow_succ,pow_two] at c
  have k : g*g = 1 := by nth_rw 1 [e]; simp
  exact h (by simpa [k] using c)

namespace Letter

def seat (s : Bool) : Letter m n → Option ℕ
  | .bond i j _ => some (if s then j.val else i.val)
  | .east i _ => if s then none else some i.val
  | .west j _ => if s then some j.val else none

def core : Letter m n → Bool
  | .bond .. => true
  | _ => false

def second : Letter m n → Bool
  | .bond _ _ t => t
  | _ => false

end Letter

namespace Supply
variable (r)

def pitch : Letter m n → K
  | .bond i j t => r.edge i j t
  | .east i t => wheel q (r.east i t)
  | .west j t => wheel p (r.west j t)

theorem tip_turn [Finite V] [Finite W] (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : Legal C e) {s : Bool} (k : e.seat s = none) :
    if s then Turning q (r.dst e) (r.pitch e) else Turning p (r.src e) (r.pitch e) := by
  cases s <;> cases e <;> simp only [Letter.seat,Bool.false_eq_true,if_false,if_true,reduceCtorEq] at k ⊢
  · exact d.turning h o ((r.west_ok _).valid _ (r.west_key l)).2 (r.related l)
  exact d.turn.turning h.turn o ((r.east_ok _).valid _ (r.east_key l)).2 (r.related l)

theorem pitch_spec [Finite V] [Finite W] (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : Legal C e) (k : e.core = false) : r.pitch e ≠ 1 ∧ (r.pitch e)^3 = 1 := by
  cases e with
  | bond => contradiction
  | east i t =>
    have c : Turning q _ _ := r.tip_turn d h o l (s := true) rfl
    exact ⟨c.ne,c.cube⟩
  | west j t =>
    have c : Turning p _ _ := r.tip_turn d h o l (s := false) rfl
    exact ⟨c.ne,c.cube⟩

theorem second_ne (l : Legal C e) (k : e.second = true) : r.pitch e ≠ 1 := by
  cases e with
  | east | west => contradiction
  | bond i j t =>
    change t = true at k
    subst t
    intro z
    have u : r.edge i j true = 1 := z
    have v := (r.bond_ok i j).valid true (r.key l)
    rw [u] at v
    exact (r.bond_ok i j).distinct (r.key l) (u.trans (r.first i j (by simpa using v)).symm)

end Supply

end Flags.Cubic

end
end Xu
