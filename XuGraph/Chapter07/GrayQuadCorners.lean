import XuGraph.Chapter07.GraySortQuad

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {C : Quad}

def Corners (C : Quad) (t a b d e : ℕ) :=
  C 0 0 = t ∧ C 0 1 = 1 ∧ C 0 2 + t = 2 ∧
  C 1 0 = 1 ∧ C 1 1 = a ∧ C 1 2 = b ∧
  C 2 0 + t = 2 ∧ C 2 1 = d ∧ C 2 2 = e

theorem Corners.eq {A : Quad} {t a b d e : ℕ} (w : Corners C t a b d e)
    (f : Full C) (u : Corners A t a b d e) (g : Full A) : C = A := by
  have sq : ∀ i j : Fin 4, i ≠ 3 → j ≠ 3 → C i j = A i j := by
    unfold Corners at w u
    intro i j
    fin_cases i <;> fin_cases j <;> simp +decide <;> omega
  have row (i : Fin 4) (k : i ≠ 3) (j : Fin 4) : C i j = A i j := by
    by_cases v : j = 3
    · subst j
      have := f.expand i
      have := g.expand i
      have := sq i 0 k (by decide)
      have := sq i 1 k (by decide)
      have := sq i 2 k (by decide)
      omega
    exact sq i j k v
  funext i j
  by_cases z : i = 3
  · subst i
    have c := f.reverse.expand j
    have d := g.reverse.expand j
    unfold flip at c d
    have := row 0 (by decide) j
    have := row 1 (by decide) j
    have := row 2 (by decide) j
    omega
  exact row i z j

theorem Fore.break (h : Fore C) (s : Shape C) (t : Full C) (i : C 0 0 = 2) :
    C 1 1 ≤ 1 := by
  by_contra! x
  have l := h.first s t
  have r := h.reverse.first s.reverse t.reverse
  have a := t.expand 1
  have b := t.reverse.expand 1
  unfold flip at r b
  have c : (0 : Fin 4).val < 2 ↔ (3 : Fin 4).val < 2 := by
    apply s.link (fun v => v.val < 2) (fun v => v.val < 2)
    intro j k
    fin_cases j <;> fin_cases k <;> simp +decide <;> omega
  exact (by decide : ¬((0 : Fin 4).val < 2 ↔ (3 : Fin 4).val < 2)) c

theorem Fore.unit (h : Fore C) (s : Shape C) (t : Full C) (i : C 0 0 = 1) :
    Corners C 1 0 1 1 0 := by
  have l := (h.first s t).resolve_right (by omega)
  have r := (h.reverse.first s.reverse t.reverse).resolve_right (by unfold flip;omega)
  unfold flip at r
  obtain ⟨_,w,x,u⟩ := l
  obtain ⟨_,y,z,v⟩ := r
  have k (a b : Fin 4) := (h.high s a b).trans i.le
  have tri (a b c d : ℕ) (s : a+b+c+d = 3) (t : a = 0)
      (f : b ≤ 1) (g : c ≤ 1) (j : d ≤ 1) : b = 1 ∧ c = 1 ∧ d = 1 := by omega
  have row := tri _ _ _ _ (t.expand 3) v (k 3 1) (k 3 2) (k 3 3)
  have col := tri _ _ _ _ (t.reverse.expand 3) u (k 1 3) (k 2 3) (k 3 3)
  unfold flip at col
  have e := h (Equiv.refl _) (Equiv.swap 1 2)
  simp +decide [mark,reorder,Equiv.swap_apply_def,w,x] at e
  have j := k 2 1
  have m : C 1 2 ≥ C 1 1 := by omega
  have a := t.expand 1
  have b := t.reverse.expand 1
  have c := t.expand 2
  unfold flip at b
  unfold Corners
  clear e
  omega

end Flags.Cubic

end
end Xu
