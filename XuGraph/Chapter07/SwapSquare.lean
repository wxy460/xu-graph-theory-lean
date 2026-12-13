import XuGraph.Chapter07.SwapProduct

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable {u v w : Perm V}

def Extra (S : Finset (Perm V)) (g h w : Perm V) :=
  w ≠ 1 ∧ g*w ∈ S ∧ h*w ∈ S

theorem ne_one (i : g.IsSwap) (d : g ≠ h) : g*h ≠ 1 := by
  intro e
  have a := inv_eq_of_mul_eq_one_right e
  exact d ((inverse i).symm.trans a)

theorem turn (i : g.IsSwap) (w : Perm V) : g*(g*w) = w := by
  rw [← mul_assoc,twice i,one_mul]

theorem square (a : Only S) (j : h ∈ S) (d : g ≠ h) (t : Extra S g h w) :
    (g*w)*(h*w) = g*h ∧ (g*w) ≠ (h*w) ∧ g ≠ g*w ∧ h ≠ h*w := by
  have e : w * (h*w) = h := by
    calc
      _ = h * ((h*w)*(h*w)) := by rw [← mul_assoc h,turn (a _ j)]
      _ = h := by rw [twice (a _ t.2.2),mul_one]
  exact ⟨by rw [mul_assoc,e],fun f => d (mul_right_cancel f),
    fun f => t.1 (mul_left_cancel (f.symm.trans (mul_one g).symm)),
    fun f => t.1 (mul_left_cancel (f.symm.trans (mul_one h).symm))⟩

theorem visible (a : Only S) (i : g ∈ S) (j : h ∈ S) (d : g ≠ h)
    (t : Extra S g h w) (x : V) : w x ≠ x ↔ g x ≠ x ∨ h x ≠ x := by
  obtain ⟨e,k,p,q⟩ := square a j d t
  have r := moves (a _ t.2.1) (a _ t.2.2) k x
  rw [e,moves (a _ i) (a _ j) d] at r
  have u := moves (a _ i) (a _ t.2.1) p x
  have v := moves (a _ j) (a _ t.2.2) q x
  rw [turn (a _ i)] at u
  rw [turn (a _ j)] at v
  tauto

theorem moved_step (a : Only S) (i : g ∈ S) (j : h ∈ S) (d : g ≠ h)
    (t : Extra S g h w) (z : V) :
    (g*w) z ≠ z → g z ≠ z ∨ h z ≠ z := by
  obtain ⟨e,k,_⟩ := square a j d t
  have r := moves (a _ t.2.1) (a _ t.2.2) k z
  rw [e,moves (a _ i) (a _ j) d] at r
  exact fun l => r.mpr (Or.inl l)

theorem apart (a : Only S) (i : g ∈ S) (j : h ∈ S) (d : g ≠ h)
    (r : g.Disjoint h) : ∃! w, Extra S g h w := by
  refine ⟨h*g,⟨ne_one (a _ j) d.symm,?_,by rwa [turn (a _ j)]⟩,?_⟩
  · rwa [← r.commute.eq,turn (a _ i)]
  intro w t
  obtain ⟨e,_,k,_⟩ := square a j d t
  obtain ⟨x,y,b,l⟩ := a _ i
  have p : g x = y := by rw [l,swap_apply_left]
  have q : g y = x := by rw [l,swap_apply_right]
  have c : h x = x := (r x).resolve_left (by rw [p];exact b.symm)
  have f : h y = y := (r y).resolve_left (by rw [q];exact b)
  have s : h*w = g := by
    rw [l] at k ⊢
    rcases exchange (a _ t.2.1) (a _ t.2.2) b (by rw [e,mul_apply,c,p])
      (by rw [e,mul_apply,f,q]) with z|z
    · exact (k (by rw [← l]; exact (z.trans l.symm).symm)).elim
    exact z
  exact (turn (a _ j) w).symm.trans (congrArg (h * ·) s)

end Swaps

end Cayley

end
end Xu
