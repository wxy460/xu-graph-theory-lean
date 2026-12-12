import XuGraph.Chapter01.PrimitiveTournaments

namespace Xu.SlowTournaments
open Matrices

def entries (n : ℕ) (x y : Fin n) := decide (x.val = y.val+1 ∨ x.val+2 ≤ y.val)

variable (n : ℕ) [NeZero n]
abbrev T := diagram (entries n)
def A := binaryMatrix (entries n)

theorem arc (x y : Fin n) : (T n).Arc x y ↔ x.val = y.val+1 ∨ x.val+2 ≤ y.val := by
  simp [T,diagram_arc,entries]

theorem tournament : (T n).Tournament := by
  apply diagram_tournament
  · intro x y a b
    simp only [entries,decide_eq_true_eq] at a b
    omega
  intro x y h
  simp only [entries,decide_eq_true_eq]
  omega

theorem descend (x y : Fin n) (le : y.val ≤ x.val) : (T n).Reaches x y := by
  generalize e : x.val - y.val = k
  induction k generalizing x with
  | zero =>
    have : x = y := Fin.ext (by omega)
    subst x
    exact .refl
  | succ k ih =>
    let z : Fin n := ⟨x.val-1,by omega⟩
    have ez : z.val = x.val-1 := rfl
    exact Relation.ReflTransGen.head ((arc n x z).mpr (.inl (by omega))) (ih z (by omega) (by omega))

theorem strong (h : 3 ≤ n) : (T n).Strong := by
  let z : Fin n := ⟨n-1,by omega⟩
  have high : z.val = n-1 := rfl
  have a : (T n).Arc 0 z := (arc n 0 z).mpr (.inr (by simp;omega))
  intro x y
  exact (descend n x 0 (Nat.zero_le _)).trans
    (Relation.ReflTransGen.head a (descend n z y (by omega)))

theorem excess {x y : Fin n} {k : ℕ} (w : (T n).WalkAt x y k) :
    k+y.val = x.val ∨ x.val + 3 ≤ k+y.val := by
  induction k generalizing x with
  | zero =>
    obtain rfl := (T n).walk_zero_iff.mp w
    exact .inl (zero_add _)
  | succ k ih =>
    obtain ⟨z,a,p⟩ := (T n).walk_succ.mp w
    have := (arc n _ _).mp a
    have := ih p
    omega

theorem extremal (h : 5 ≤ n) : (T n).Primitive ∧ (T n).exponent = n+2 := by
  have e : (T n).order = n := Fintype.card_fin _
  obtain ⟨p,le⟩ := (T n).exponent_large (tournament n) (strong n (by omega)) (e.symm ▸ h)
  rw [e] at le
  refine ⟨p,le_antisymm le (le_of_not_gt fun lt => ?_)⟩
  let z : Fin n := ⟨n-1,by omega⟩
  have hi : z.val = n-1 := rfl
  have := excess n (((T n).all_iff p (k := n+1) (by omega)).mpr (by omega) z 0)
  simp only [Fin.val_zero] at this
  omega

theorem matrix_exponent (h : 5 ≤ n) : Primitive (A n) ∧ exponent (A n) = n+2 := by
  rw [A,binary_primitive,binary_exponent]
  exact extremal n h

end Xu.SlowTournaments
