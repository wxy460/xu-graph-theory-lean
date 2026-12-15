import XuGraph.Chapter07.GrayChoices

namespace Xu
open Finset
section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}
variable {J : Type} {H : Type} [Group H] {w : Wiring I m n} {α : K ≃* H} {f₀ : I → K} {f₁ : I → H}

abbrev Word (I : Type) := List (I × Bool)

def applyWord (f : I → K) : Word I → K
  | [] => 1
  | (i,t)::l => spinBy (f i) t * applyWord f l

theorem applyWord_append (f : I → K) (u v : Word I) :
    applyWord f (u ++ v) = applyWord f u * applyWord f v := by
  induction u with
  | nil => simp [applyWord]
  | cons a l ih => simp [applyWord,ih,mul_assoc]

namespace Layout

def part (P : Layout I m n) (s : Bool) (i : I) (t : Bool) : Word I :=
  let j := P.along s i t
  if (P.letter i).seat s = none then [(i,t)] else if s then
    (if (P.letter i).core then [(i,false)] else []) ++
    (if (P.letter j).core then [(j,true)] else [])
  else []

theorem part_spec (P : Layout I m n) (f : I → K) (s : Bool) (i : I) (t : Bool) :
    applyWord f (P.part s i t) = P.gain f s i t := by
  unfold part gain changeBy Letter.bias
  dsimp
  split
  · simp [applyWord]
  split
  · split <;> split <;> simp [applyWord,spinBy]
  rfl

variable [DecidableEq I]

def paths (P : Layout I m n) : ℕ → Bool → I → I → List (Word I)
  | 0, _, i, j => if i = j then [[]] else []
  | n+1, s, i, j =>
    ((P.paths n (!s) (P.along s i false) j).map (P.part s i false ++ ·)) ++
    ((P.paths n (!s) (P.along s i true) j).map (P.part s i true ++ ·))

theorem paths_spec [DecidableEq K] (P : Layout I m n) (f : I → K) (n : ℕ) (s : Bool)
    (i j : I) (g a : K) :
    tally (P.moves f) n s (i,g) (j,a) =
      (P.paths n s i j).countP (fun v => decide (g * applyWord f v = a)) := by
  induction n generalizing s i g with
  | zero =>
    by_cases u : i = j
    · subst i
      simp [tally,paths,applyWord,List.countP_cons]
    simp [tally,paths,u]
  | succ n ih =>
    rw [tally,paths,List.countP_append,List.countP_map,List.countP_map]
    simp only [moves,ih,Function.comp_def,applyWord_append,part_spec,mul_assoc]

def amplitude [DecidableEq K] (f : I → K) (l : List (Word I)) :=
  l.countP (fun v => decide (applyWord f v = 1))

theorem same [Finite V] [Finite W] [DecidableEq K]
    (t : Plays R (P.moves f₀)) (h : Board R) (n : ℕ) (i j : I) :
    amplitude f₀ (P.paths n false i i) = amplitude f₀ (P.paths n false j j) := by
  simpa only [amplitude,paths_spec,one_mul] using
    t.return_count h n false (i,1) (j,1)

end Layout

end Flags.Cubic

end
end Xu
