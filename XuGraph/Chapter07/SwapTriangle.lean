import XuGraph.Chapter07.SwapSquare

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

theorem triangle_step (i : g.IsSwap) (d : x ≠ y) (e : x ≠ z)
    (h : ∀ v, g v ≠ v → swap x y v ≠ v ∨ swap x z v ≠ v)
    (l : g ≠ swap x y) : g = swap x z ∨ g = swap y z := by
  obtain ⟨p,q,w,rfl⟩ := i
  have u (v : V) (k : swap p q v ≠ v) : v = x ∨ v = y ∨ v = z := by
    have t := h _ k
    rw [points d,points e] at t
    tauto
  have t := u p ((points w).mpr (Or.inl rfl))
  have r := u q ((points w).mpr (Or.inr rfl))
  rcases t with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl <;> grind [swap_comm]

theorem different (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) :
    swap x y * swap x z ≠ swap x z * swap x y := by
  intro l
  have h := DFunLike.congr_fun l x
  rw [mul_apply,mul_apply,swap_apply_left,swap_apply_left,swap_apply_of_ne_of_ne e.symm f.symm,
    swap_apply_of_ne_of_ne d.symm f] at h
  exact f h.symm

theorem missing (a : Only S) (d : x ≠ y) (e : x ≠ z) (f : y ≠ z)
    (i : swap x y ∈ S) (j : swap x z ∈ S) {w : Perm V}
    (t : Extra S (swap x y) (swap x z) w) : swap y z ∈ S := by
  have p := (swap_injective_of_left x).ne f
  obtain ⟨r,_,b,_⟩ := square a j p t
  rcases triangle_step (a _ t.2.1) d e (moved_step a i j p t) b.symm with h|h
  · rw [h] at r
    have v : swap x z * w = swap y z := by
      calc
        _ = swap x z * (swap x z * (swap x z * w)) := (turn (a _ j) _).symm
        _ = swap x z * (swap x y * swap x z) := by rw [r]
        _ = swap y z := by rw [← mul_assoc,swap_comm x y,swap_mul_swap_mul_swap d.symm f,swap_comm]
    exact v ▸ t.2.2
  exact h ▸ t.2.1

theorem adjacent_turn (d : x ≠ y) (_e : x ≠ z) (f : y ≠ z)
    (_i : swap x y ∈ S) (j : swap x z ∈ S) (k : swap y z ∈ S) :
    Extra S (swap x y) (swap x z) (swap x y * swap x z) := by
  refine ⟨ne_one ⟨x,y,d,rfl⟩ ((swap_injective_of_left x).ne f),
    by rwa [turn (show (swap x y).IsSwap from ⟨x,y,d,rfl⟩)],?_⟩
  rw [← mul_assoc,swap_comm x y,swap_mul_swap_mul_swap d.symm f,swap_comm]
  exact k

theorem meet (a : Only S) (i : g ∈ S) (j : h ∈ S) (b : g x ≠ x) (c : h x ≠ x)
    (p : g ≠ h) : ¬∃! w, Extra S g h w := by
  have d := Ne.symm b
  have e := Ne.symm c
  obtain ⟨y,r,s⟩ : ∃ y, x ≠ y ∧ g = swap x y := ⟨g x,d,describe (a _ i) b⟩
  obtain ⟨z,u,t⟩ : ∃ z, x ≠ z ∧ h = swap x z := ⟨h x,e,describe (a _ j) c⟩
  subst g h
  have f : y ≠ z := fun l => p (by rw [l])
  rintro ⟨w,l,v⟩
  have k := missing a r u f i j l
  have m := v _ (adjacent_turn r u f i j k)
  have q := adjacent_turn u r f.symm j i (by rwa [swap_comm])
  exact different r u f (m.trans (v _ ⟨q.1,q.2.2,q.2.1⟩).symm)

theorem intersection_iff (a : Only S) (i : g ∈ S) (j : h ∈ S) (p : g ≠ h) :
    (∃ x, g x ≠ x ∧ h x ≠ x) ↔ ¬∃! w, Extra S g h w := by
  refine ⟨fun ⟨_,u,v⟩ => meet a i j u v p, fun k => ?_⟩
  by_contra! t
  exact k (apart a i j p fun x => or_iff_not_imp_left.mpr (t x))

end Swaps

end Cayley

end
end Xu
