import XuGraph.Chapter06.FlowArithmetic

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph
variable [Fintype E] [Fintype V]

theorem split_step (a : D.KFlow (k+2) f) (b : ∀ i, 0 ≤ f i) :
    ∃ p q, D.KFlow 2 p ∧ (∀ i, 0 ≤ p i) ∧ D.KFlow (k+1) q ∧ (∀ i, 0 ≤ q i) ∧
      ∀ i, f i = p i + q i := by
  obtain ⟨g,p,s,t,e⟩ := a.1.reduce (Nat.succ_pos k)
  have pair (i) : (p i = 0 ∧ f i < (k : ℤ) + 1) ∨ (p i = 1 ∧ 0 < f i) := by
    have u := abs_lt.mp (s.2 i)
    have l := b i
    have v := abs_lt.mp (a.2 i)
    have q := e i
    push_cast at u v q
    have z : 0 ≤ p i := by
      by_contra! h
      nlinarith [show p i ≤ -1 by omega]
    have w : p i ≤ 1 := by
      by_contra! h
      nlinarith [show 2 ≤ p i by omega]
    rcases (by omega : p i = 0 ∨ p i = 1) with r|r <;> rw [r] at q
    · rw [mul_zero] at q
      omega
    rw [mul_one] at q
    omega
  refine ⟨p,fun i => f i - p i,⟨t,?_⟩,?_,⟨a.1.sub t,?_⟩,?_,fun i => by dsimp;omega⟩
  · intro i
    have := pair i
    rw [abs_lt]
    omega
  · intro i
    have := pair i
    omega
  · intro i
    have := pair i
    have := b i
    have := abs_lt.mp (a.2 i)
    dsimp
    rw [abs_lt]
    omega
  intro i
  have := pair i
  have := b i
  dsimp
  omega

theorem nonnegative_split (a : D.KFlow (k+1) f) (b : ∀ i, 0 ≤ f i) :
    ∃ F : Fin k → E → ℤ, (∀ j, D.KFlow 2 (F j) ∧ ∀ i, 0 ≤ F j i) ∧
      ∀ i, f i = ∑ j, F j i := by
  induction k generalizing f with
  | zero =>
    refine ⟨Fin.elim0,fun j => j.elim0,fun i => ?_⟩
    have := abs_lt.mp (a.2 i)
    simp only [Finset.univ_eq_empty,Finset.sum_empty]
    omega
  | succ k ih =>
    obtain ⟨p,q,t,u,y,z,c⟩ := split_step a b
    obtain ⟨F,w,l⟩ := ih y z
    refine ⟨Fin.cons p F,?_,fun i => ?_⟩
    · intro j
      refine Fin.cases ?_ (fun r => ?_) j
      · exact ⟨t,u⟩
      simpa using w r
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero,Fin.cons_succ] using (c i).trans (congrArg (p i + ·) (l i))

theorem nonnegative_components (a : D.KFlow k f) (u : 0 < k) (b : ∀ i, 0 ≤ f i) :
    ∃ F : Fin (k-1) → E → ℤ, (∀ j, D.KFlow 2 (F j) ∧ ∀ i, 0 ≤ F j i) ∧
      ∀ i, f i = ∑ j, F j i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.ne'
  exact nonnegative_split a b

theorem ModFlow.odd [DecidableEq V] (h : D.ModFlow (2*k) f) :
    D.underlying.EvenOn (univ.filter fun i => Odd (f i)) := by
  have a : D.ModFlow 2 f := fun x => dvd_trans (by push_cast;exact dvd_mul_right _ _) (h x)
  obtain ⟨g,c,w⟩ := a.lift (by decide)
  have eq : (univ.filter fun i => Odd (f i)) = (univ.filter fun i => Odd (g i)) := by
    ext i
    simp only [mem_filter,Int.odd_iff]
    have r : f i % 2 = g i % 2 := (w i).eq
    rw [r]
  rw [eq]
  exact c.1.odd

end DGraph

end
end Xu
