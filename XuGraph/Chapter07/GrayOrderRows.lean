import XuGraph.Chapter07.GrayQuotient

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}

def reorder (C : Fin m → Fin n → ℕ) (e : Equiv.Perm (Fin m)) (f : Equiv.Perm (Fin n)) :=
  fun i j => C (e i) (f j)

def MaximalOrder (C : Fin m → Fin n → ℕ) (score : (Fin m → Fin n → ℕ) → ℕ) :=
  ∀ e f, score (reorder C e f) ≤ score C

theorem Matches.maximize (a : Matches R p q x₀ y₀ C)
    (score : (Fin m → Fin n → ℕ) → ℕ) :
    ∃ A : Fin m → Fin n → ℕ, Fits R p q A ∧ MaximalOrder A score := by
  let S := Equiv.Perm (Fin m) × Equiv.Perm (Fin n)
  letI := Fintype.ofFinite S
  obtain ⟨⟨e,f⟩,_,h⟩ := Finset.exists_max_image (univ : Finset S)
    (fun u => score (reorder C u.1 u.2)) univ_nonempty
  exact ⟨_,(a.permute e f).fits,fun g t => h (g.trans e,t.trans f) (mem_univ _)⟩

theorem Shape.cell (s : Shape C) (i : Fin m) (j : Fin n) :
    C i j ≤ 3 := (Finset.single_le_sum (f := C i) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans (s.row i)

theorem Shape.isolated (s : Shape C) (i : Fin m) (j : Fin n)
    (l : ∀ b, 0 < C i b → b = j) (r : ∀ a, 0 < C a j → a = i) :
    ∀ b, b = j := by
  intro b
  refine (s.link (· = i) (· = j) ?_ i b).mp rfl
  rintro u v k
  exact ⟨by rintro rfl; exact l _ k,by rintro rfl;exact r _ k⟩

theorem Shape.two (s : Shape C) (b : 2 ≤ n) (i : Fin m) (j : Fin n) :
    C i j ≤ 2 := by
  by_contra! t
  have ex (x : Fin n) := s.isolated i j (by
    intro w l
    by_contra u
    have k := Finset.sum_le_sum_of_subset_of_nonneg (s := {w,j}) (t := univ)
      (f := C i) (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair u] at k
    have := s.row i
    omega) (by
    intro w l
    by_contra u
    have k := Finset.sum_le_sum_of_subset_of_nonneg (s := {w,i}) (t := univ)
      (f := fun z => C z j) (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair u] at k
    dsimp only at k
    have := s.col j
    omega) x
  have v := (ex ⟨0,by omega⟩).trans (ex ⟨1,by omega⟩).symm
  exact zero_ne_one (congrArg Fin.val v)

def Box (a b c d : ℕ) : Fin 2 → Fin 2 → ℕ := ![![a,b],![c,d]]

theorem box_eq {C : Fin 2 → Fin 2 → ℕ} {a b c d : ℕ}
    (w : C 0 0 = a ∧ C 0 1 = b ∧ C 1 0 = c ∧ C 1 1 = d) : C = Box a b c d := by
  funext i j
  fin_cases i <;> fin_cases j
  · exact w.1
  · exact w.2.1
  · exact w.2.2.1
  exact w.2.2.2

theorem Shape.connected2 {C : Fin 2 → Fin 2 → ℕ} (s : Shape C) :
    0 < C 0 1 + C 1 0 := by
  by_contra! t
  have e := s.isolated 0 0 (by intro b;fin_cases b <;> simp; omega)
    (by intro i;fin_cases i <;> simp; omega) 1
  exact one_ne_zero e

theorem MaximalOrder.corner {A : Fin m → Fin n → ℕ} {i : Fin m} {j : Fin n}
    (h : MaximalOrder A (fun B => B i j)) (a : Fin m) (b : Fin n) : A a b ≤ A i j := by
  simpa [reorder] using h (Equiv.swap i a) (Equiv.swap j b)

end Flags.Cubic

end
end Xu
