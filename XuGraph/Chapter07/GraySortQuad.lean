import XuGraph.Chapter07.GrayOrderRows

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
abbrev Quad := Fin 4 → Fin 4 → ℕ
variable {C : Quad}

def mark (C : Quad) : ℕ :=
  100000 * C 0 0 + 1000 * (C 0 1 + C 1 0) + 100 * (C 0 2 + C 2 0) +
  10 * (C 1 2 + C 2 1) + C 2 2

def Fore (C : Quad) := MaximalOrder C mark

theorem Fore.reverse (h : Fore C) : Fore (flip C) := by
  have t (A : Quad) : mark (flip A) = mark A := by unfold mark flip;ring
  intro e f
  change mark (flip (reorder C f e)) ≤ mark (flip C)
  rw [t,t]
  exact h f e

theorem Fore.high (h : Fore C) (s : Shape C) (i j : Fin 4) : C i j ≤ C 0 0 := by
  have w := h (Equiv.swap 0 i) (Equiv.swap 0 j)
  simp only [mark,reorder,Equiv.swap_apply_left] at w
  have b := s.two (by decide)
  have := b 0 1
  have := b 1 0
  have := b 0 2
  have := b 2 0
  have := b 1 2
  have := b 2 1
  have := b 2 2
  omega

theorem Fore.sorted (h : Fore C) (s : Shape C) :
    C 0 1 ≥ C 0 2 ∧ C 0 2 ≥ C 0 3 ∧
    (C 0 2 = C 0 3 → C 1 2 ≥ C 1 3 ∧ (C 1 2 = C 1 3 → C 2 2 ≥ C 2 3)) := by
  have a := h (Equiv.refl _) (Equiv.swap 1 2)
  have b := h (Equiv.refl _) (Equiv.swap 2 3)
  simp +decide [mark,reorder,Equiv.swap_apply_def] at a b
  have := s.two (by decide) 2 1
  have := s.two (by decide) 1 2
  have := s.two (by decide) 2 2
  omega

def Full (C : Quad) := (∀ i, ∑ j, C i j = 3) ∧ (∀ j, ∑ i, C i j = 3)

theorem Full.reverse (h : Full C) : Full (flip C) := ⟨h.2,h.1⟩

theorem Full.expand (h : Full C) (i : Fin 4) :
    C i 0 + C i 1 + C i 2 + C i 3 = 3 := by
  simpa [Fin.sum_univ_succ,add_assoc] using h.1 i

theorem Fore.first (h : Fore C) (s : Shape C) (t : Full C) :
    (C 0 0 = 1 ∧ C 0 1 = 1 ∧ C 0 2 = 1 ∧ C 0 3 = 0) ∨
    (C 0 0 = 2 ∧ C 0 1 = 1 ∧ C 0 2 = 0 ∧ C 0 3 = 0) := by
  have := h.high s 0 1
  have := h.sorted s
  have := s.two (by decide) 0 0
  have := t.expand 0
  omega

end Flags.Cubic

end
end Xu
