import XuGraph.Chapter07.SwapTree

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

theorem describe (p : g.IsSwap) (d : g x ≠ x) : g = swap x (g x) := by
  obtain ⟨i,j,_,rfl⟩ := p
  by_cases a : x = i
  · rw [a,swap_apply_left]
  by_cases b : x = j
  · rw [b,swap_apply_right,swap_comm]
  exact (d (swap_apply_of_ne_of_ne a b)).elim

theorem points (d : x ≠ y) : swap x y z ≠ z ↔ z = x ∨ z = y := by
  constructor
  · intro h
    exact or_iff_not_imp_left.mpr fun i => Classical.byContradiction fun j =>
      h (swap_apply_of_ne_of_ne i j)
  rintro (rfl|rfl) <;> simp [d,d.symm]

theorem double (i : g.IsSwap) (j : h.IsSwap) (d : g ≠ h)
    (a : g x ≠ x) (b : h x ≠ x) (c : g y ≠ y) (t : h y ≠ y) : x = y := by
  rw [describe i a] at c
  rw [describe j b] at t
  by_contra e
  have s := ((points a.symm).mp c).resolve_left (Ne.symm e)
  have r := ((points b.symm).mp t).resolve_left (Ne.symm e)
  exact d ((describe i a).trans ((s.symm.trans r) ▸ (describe j b).symm))

theorem inverse (p : g.IsSwap) : g⁻¹ = g := by
  obtain ⟨x,y,_,rfl⟩ := p
  exact swap_inv x y

theorem twice (p : g.IsSwap) : g * g = 1 := by
  exact (congrArg (fun r => r*g) (inverse p)).symm.trans (inv_mul_cancel g)

theorem moves (i : g.IsSwap) (j : h.IsSwap) (d : g ≠ h) (x : V) :
    (g*h) x ≠ x ↔ g x ≠ x ∨ h x ≠ x := by
  have t : (g*h) x = x ↔ h x = g x := by
    change g (h x) = x ↔ _
    rw [← g.eq_symm_apply]
    change h x = g⁻¹ x ↔ _
    rw [inverse i]
  rw [ne_eq,t]
  constructor
  · intro a
    by_contra! q
    exact a (q.2.trans q.1.symm)
  intro r e
  rw [e,or_self] at r
  exact d ((describe i r).trans (by rw [← e];exact (describe j (e.symm ▸ r)).symm))

theorem exchange (i : g.IsSwap) (j : h.IsSwap) (a : x ≠ y) (e : (g*h) x = y)
    (r : (g*h) y = x) : g = swap x y ∨ h = swap x y := by
  rw [mul_apply] at e r
  by_cases t : h x = x
  · rw [t] at e
    exact Or.inl ((describe i (show g x ≠ x by rwa [e,ne_comm])).trans (by rw [e]))
  by_cases b : h x = y
  · exact Or.inr ((describe j t).trans (by rw [b]))
  have m : h y = y := by rw [describe j t];exact swap_apply_of_ne_of_ne a.symm (Ne.symm b)
  rw [m] at r
  have q : g = swap y x := (describe i (show g y ≠ y by rwa [r])).trans (by rw [r])
  exact Or.inl (q.trans (swap_comm _ _))

end Swaps

end Cayley

end
end Xu
