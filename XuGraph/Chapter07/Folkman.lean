import XuGraph.Chapter07.SmallFlags
import XuGraph.Chapter07.QuadraticSeed

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def HasSemi (n : ℕ) :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq V) (G : UGraph V E),
    G.order = n ∧ G.Simple ∧ G.Connected ∧ G.Semisymmetric

def AllMultiples (m : ℕ) := ∀ n, m ∣ n → 0 < n → HasSemi (4*n)

theorem Seed.all {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] {R : V → W → Prop} [DecidableRel R] (s : Seed R m k) : AllMultiples m := by
  rintro _ ⟨l,rfl⟩ p
  haveI : NeZero l := ⟨fun e => by simp [e] at p⟩
  obtain ⟨o,g,c,_,t⟩ := s.expanded l
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,diagram (expand R l),o,g,c,t⟩

theorem AllMultiples.of_dvd (h : AllMultiples m) (d : m ∣ n) : AllMultiples n :=
  fun i e => h i (dvd_trans d e)

theorem small_product {a b : ℕ} (u : 2 ≤ a) (v : a < 5) (x : 2 ≤ b) (y : b < 5)
    (h : 5 ≤ a*b) : AllMultiples (a*b) := by
  have w : 6 ∣ a*b ∨ 8 ∣ a*b ∨ 9 ∣ a*b := by
    interval_cases a <;> interval_cases b <;> norm_num at *
  exact w.elim seed6.all.of_dvd (fun t => t.elim seed8.all.of_dvd seed9.all.of_dvd)

theorem all_multiples (h : 5 ≤ m) : AllMultiples m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases p : m.Prime
    · letI : Fact m.Prime := ⟨p⟩
      exact (Quadratic.seed h).all
    obtain ⟨a,⟨b,rfl⟩,i,j⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega)).mp p
    have g : 2 ≤ b := by
      by_contra! l
      interval_cases b <;> simp at j
    have f : b < a*b := by nlinarith
    by_cases l : 5 ≤ a
    · exact (ih a j l).of_dvd (dvd_mul_right _ _)
    by_cases r : 5 ≤ b
    · exact (ih b f r).of_dvd (dvd_mul_left _ _)
    exact small_product i (by omega) g (by omega) h

theorem folkman (m : ℕ) (h : 5 ≤ m) : HasSemi (4*m) :=
  all_multiples h m (dvd_refl _) (by omega)

def folkRel := expand (incidence (parts 5 1)) 1

instance : DecidableRel folkRel := inferInstanceAs (DecidableRel (expand (incidence (parts 5 1)) 1))

def folkGraph := diagram folkRel

theorem figure712_left : folkGraph.order = 20 ∧ folkGraph.Simple ∧ folkGraph.Connected ∧
    folkGraph.Regular 4 ∧ folkGraph.Semisymmetric :=
  seed5.expanded 1

end Flags

end
end Xu
