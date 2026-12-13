import XuGraph.Chapter07.EvenProducts
import XuGraph.Chapter07.SwapTree

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

def AN (a b c : V) : Finset (alternatingGroup V) :=
  univ.filter fun p => ∃ i, c ≠ i ∧ p.val = swap a b * swap c i

def AG (a b : V) : Finset (alternatingGroup V) :=
  univ.filter fun p => ∃ x i, (x = a ∨ x = b) ∧ a ≠ i ∧ b ≠ i ∧ p.val = swap a b * swap x i

variable {p : alternatingGroup V}

theorem an_mem : p ∈ AN a b c ↔ ∃ i, c ≠ i ∧ p.val = swap a b * swap c i := by simp [AN]

theorem ag_mem : p ∈ AG a b ↔
    ∃ x i, (x = a ∨ x = b) ∧ a ≠ i ∧ b ≠ i ∧ p.val = swap a b * swap x i := by simp [AG]

omit [Fintype V] in
theorem rotation (d : a ≠ b) (e : a ≠ i) (f : b ≠ i) :
    (swap a b * swap b i) a = b ∧ (swap a b * swap b i) b = i ∧
      (swap a b * swap b i) i = a ∧ ∀ y, y ≠ a → y ≠ b → y ≠ i →
        (swap a b * swap b i) y = y := by
  refine ⟨?_,?_,?_,fun y h k l => ?_⟩
  · rw [mul_apply,swap_apply_of_ne_of_ne d e,swap_apply_left]
  · rw [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne e.symm f.symm]
  · rw [mul_apply,swap_apply_right,swap_apply_right]
  rw [mul_apply,swap_apply_of_ne_of_ne k l,swap_apply_of_ne_of_ne h k]

omit [Fintype V] in
theorem back (e : a ≠ i) (f : b ≠ i) :
    (swap a b * swap b i)⁻¹ = swap a b * swap a i := by
  rw [mul_inv_rev,swap_inv,swap_inv]
  have t : swap a i = swap a b * swap b i * swap a b := by
    rw [swap_comm b i,swap_comm a b,swap_mul_swap_mul_swap f.symm e.symm]
  rw [t,← mul_assoc,← mul_assoc,swap_mul_self,one_mul]

theorem both (e : a ≠ i) (f : b ≠ i) :
    ((p.val = swap a b * swap b i ∨ p.val = (swap a b * swap b i)⁻¹) ↔
      (p.val = swap a b * swap b i ∨ p.val = swap a b * swap a i)) := by rw [back e f]

theorem graph_steps : p ∈ AG a b ↔
    ∃ i, a ≠ i ∧ b ≠ i ∧ (p.val = swap a b * swap b i ∨ p.val = (swap a b * swap b i)⁻¹) := by
  rw [ag_mem]
  constructor
  · rintro ⟨x,i,h,e,f,w⟩
    refine ⟨i,e,f,(both e f).mpr ?_⟩
    rcases h with rfl|rfl <;> tauto
  rintro ⟨i,e,f,u⟩
  rcases (both e f).mp u with w|w
  · exact ⟨b,i,.inr rfl,e,f,w⟩
  exact ⟨a,i,.inl rfl,e,f,w⟩

theorem network_steps (e : a ≠ c) (f : b ≠ c) : p ∈ AN a b c ↔
    p.val = swap a b * swap b c ∨ p.val = (swap a b * swap b c)⁻¹ ∨
      ∃ i, a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ p.val = swap a b * swap c i := by
  rw [an_mem,back e f]
  constructor
  · rintro ⟨i,d,w⟩
    by_cases u : a = i
    · exact Or.inr (Or.inl (by subst i; rwa [swap_comm a c]))
    by_cases v : b = i
    · exact Or.inl (by subst i; rwa [swap_comm b c])
    exact Or.inr (Or.inr ⟨i,u,v,d,w⟩)
  rintro (w|w|⟨i,_,_,d,w⟩)
  · exact ⟨b,f.symm,by rwa [swap_comm c b]⟩
  · exact ⟨a,e.symm,by rwa [swap_comm c a]⟩
  exact ⟨i,d,w⟩

end Alternating

end Cayley

end
end Xu
