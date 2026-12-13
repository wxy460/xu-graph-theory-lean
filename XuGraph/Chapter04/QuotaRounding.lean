import XuGraph.Chapter04.TightShores

namespace Xu.Quota
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {g : Finset V → ℕ} {b : V → ℕ}
  {m : ℕ} {x y : V}

def move (b : V → ℕ) (x y v : V) := if v = x then b v - 1 else if v = y then b v + 1 else b v

omit [Fintype V] in
theorem move_sum (n : x ≠ y) (o : ¬2 ∣ b x) (S : Finset V) :
    (∑ v ∈ S, move b x y v) + (if x ∈ S then 1 else 0) =
    (∑ v ∈ S, b v) + (if y ∈ S then 1 else 0) := by
  have a : (∑ v ∈ S, (move b x y v + if v = x then 1 else 0)) =
      ∑ v ∈ S, (b v + if v = y then 1 else 0) := by
    apply sum_congr rfl
    intro v _
    by_cases h : v = x
    · subst v
      simp [move,n]
      omega
    by_cases i : v = y <;> simp [move,h,i,n.symm]
  simpa [sum_add_distrib] using a

theorem Feasible.move_one (f : Feasible g m b) (n : x ≠ y) (o : ¬2 ∣ b x)
    (h : ∀ T, Tight g b T → x ∈ T → y ∈ T) : Feasible g m (move b x y) := by
  refine ⟨?_,fun S i j => ?_⟩
  · simpa [f.1] using move_sum n o univ
  have a := move_sum n o S
  have d := f.2 _ i j
  by_cases r : x ∈ S
  · rw [if_pos r] at a
    by_cases e : (∑ v ∈ S, b v) = 2*g S
    · rw [if_pos (h S ⟨i,j,e⟩ r)] at a
      omega
    omega
  rw [if_neg r] at a
  omega

theorem integral (c : Crossing g) (f : Feasible g m b) :
    ∃ w : V → ℕ, (∑ v, w v) = m ∧ ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty →
      g S ≤ ∑ v ∈ S, w v := by
  classical
  let odd := fun a : V → ℕ => univ.filter fun v => ¬2 ∣ a v
  let D : Set (Finset V) := {A | ∃ a, Feasible g m a ∧ A = odd a}
  obtain ⟨_,⟨a,r,rfl⟩,small⟩ := (Set.toFinite D).exists_minimal (show D.Nonempty from ⟨_,b,f,rfl⟩)
  have even : ∀ v, 2 ∣ a v := by
    by_contra! h
    obtain ⟨x,y,n,p,q,z⟩ := paired c r h
    have sub : odd (move a x y) ⊆ odd a := by
      simp only [odd,subset_iff,mem_filter,mem_univ,true_and,move]
      intro v
      split_ifs with e d
      · subst v;exact fun _ => p
      · subst v;exact fun _ => q
      exact id
    have w := small ⟨_,r.move_one n p z,rfl⟩ sub (show x ∈ odd a from mem_filter.mpr ⟨mem_univ _,p⟩)
    simp [odd,move] at w
    omega
  let w := fun v => a v / 2
  have twice (S : Finset V) : 2 * (∑ v ∈ S, w v) = ∑ v ∈ S, a v := by
    rw [mul_sum]
    exact sum_congr rfl fun v _ => Nat.mul_div_cancel' (even v)
  refine ⟨w,?_,fun S i j => ?_⟩
  · have eq := (twice univ).trans r.1
    omega
  have d := r.2 _ i j
  rw [← twice] at d
  omega

end Xu.Quota
