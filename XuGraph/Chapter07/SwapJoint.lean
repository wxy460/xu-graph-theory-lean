import XuGraph.Chapter07.SwapTriangle

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable {r : Perm V}

def Joint (g h r : Perm V) := ∃ x, g x ≠ x ∧ h x ≠ x ∧ r x ≠ x

def Touch (g h : Perm V) := ∃ x, g x ≠ x ∧ h x ≠ x

theorem endpoints (i : g.IsSwap) (d : x ≠ y) (p : g x ≠ x) (q : g y ≠ y) :
    g = swap x y := by
  nth_rw 1 [describe i p] at q
  exact (describe i p).trans (by rw [((points p.symm).mp q).resolve_left d.symm])

theorem triangle_neighbor (d : x ≠ y) (e : x ≠ z) (f : y ≠ z) (i : swap x y ∈ S)
    (j : swap x z ∈ S) (k : swap y z ∈ S) :
    ∃ w, Extra S (swap x y) (swap x z) w ∧ swap y z * w ∈ S := by
  refine ⟨_,adjacent_turn d e f i j k,?_⟩
  have l : swap y z = swap x y * swap x z * swap x y := by
    rw [swap_comm x z,swap_mul_swap_mul_swap e.symm f.symm,swap_comm]
  rw [l,← mul_assoc, mul_assoc _ (swap x y) (swap x y),swap_mul_self,mul_one,
    mul_assoc,swap_mul_self,mul_one]
  exact i

theorem joint_iff (a : Only S) (i : g ∈ S) (j : h ∈ S) (k : r ∈ S)
    (p : g ≠ h) (q : g ≠ r) (l : h ≠ r) :
    Joint g h r ↔ Touch g h ∧ Touch g r ∧ Touch h r ∧
      ¬∃ w, Extra S g h w ∧ r*w ∈ S := by
  constructor
  · rintro ⟨x,u,v,t⟩
    refine ⟨⟨x,u,v⟩,⟨x,u,t⟩,⟨x,v,t⟩,?_⟩
    rintro ⟨w,b,c⟩
    have m := r.injective.ne t
    have f := (visible a i k q ⟨b.1,b.2.1,c⟩ (r x)).mpr (Or.inr m)
    rcases (visible a i j p b _).mp f with s|s
    · exact t (double (a _ i) (a _ k) q u t s m).symm
    exact t (double (a _ j) (a _ k) l v t s m).symm
  rintro ⟨⟨x,u,v⟩,⟨y,s,t⟩,⟨z,b,c⟩,h0⟩
  by_cases f : r x ≠ x
  · exact ⟨x,u,v,f⟩
  have d : x ≠ y := fun e => f (e.symm ▸ t)
  have e : x ≠ z := fun e => f (e.symm ▸ c)
  have w : y ≠ z := fun o => d (double (a _ i) (a _ j) p u v s (o.symm ▸ b))
  have ig := endpoints (a _ i) d u s
  have ih := endpoints (a _ j) e v b
  have ir := endpoints (a _ k) w t c
  subst g h r
  exact (h0 (triangle_neighbor d e w i j k)).elim

end Swaps

end Cayley

end
end Xu
