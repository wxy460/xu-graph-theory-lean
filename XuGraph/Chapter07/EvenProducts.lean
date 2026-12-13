import XuGraph.Chapter07.SwapProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

variable {K : Subgroup (Perm V)}

omit [Fintype V] in
theorem paired (p : ∀ x y : Perm V, x.IsSwap → y.IsSwap → x*y ∈ K)
    (L : List (Perm V)) (t : ∀ x ∈ L, x.IsSwap) (d : Even L.length) :
    L.prod ∈ K := by
  match L with
  | [] => exact K.one_mem
  | [_] => simp at d
  | x :: y :: l =>
    have e : Even l.length := by simpa [Nat.even_add_one] using d
    rw [List.prod_cons,List.prod_cons,← mul_assoc]
    exact K.mul_mem (p x y (t x (by simp)) (t y (by simp)))
      (paired p l (fun z h => t z (by simp [h])) e)

theorem paired_generates (p : ∀ x y : Perm V, x.IsSwap → y.IsSwap → x*y ∈ K) :
    alternatingGroup V ≤ K := by
  intro r h
  obtain ⟨l,rfl,t⟩ := Swaps.factor r
  exact paired p _ t ((prod_list_swap_mem_alternatingGroup_iff_even_length t).mp h)

omit [Fintype V] in
theorem exchange (e : g.IsSwap) (p : h.IsSwap) (q : g*h ∈ K) : h*g ∈ K := by
  simpa [Swaps.inverse e, Swaps.inverse p] using K.inv_mem q

omit [Fintype V] in
theorem extend (e : g.IsSwap) (c : V) (t : ∀ i : V, c ≠ i → g * swap c i ∈ K)
    (h : Perm V) (q : h.IsSwap) : g*h ∈ K := by
  obtain ⟨i,j,d,rfl⟩ := q
  by_cases p : c = i
  · subst i; exact t j d
  by_cases r : c = j
  · subst j; rw [swap_comm];exact t i d.symm
  have m := K.mul_mem (K.mul_mem (t j r) (exchange e ⟨c,i,p,rfl⟩ (t i p))) (t j r)
  rw [mul_assoc,mul_assoc (swap c i),← mul_assoc g,Swaps.twice e,one_mul] at m
  rw [Swaps.conjugate (Ne.symm p) d,swap_comm i c]
  simpa only [mul_assoc] using m

theorem star (e : g.IsSwap) (c : V) (t : ∀ i : V, c ≠ i → g * swap c i ∈ K) :
    alternatingGroup V ≤ K := by
  apply paired_generates
  intro x y i j
  have u := K.mul_mem (exchange e i (extend e c t x i)) (extend e c t y j)
  rwa [mul_assoc,← mul_assoc g,Swaps.twice e,one_mul] at u

def image (S : Finset (alternatingGroup V)) :=
  (Subgroup.closure (S : Set (alternatingGroup V))).map (alternatingGroup V).subtype

theorem in_image (h : g ∈ alternatingGroup V) (t : (⟨g,h⟩ : alternatingGroup V) ∈ S) :
    g ∈ image S :=
  Subgroup.mem_map.mpr ⟨_,Subgroup.subset_closure t,rfl⟩

theorem full (e : alternatingGroup V ≤ image S) : Generates S := by
  apply top_unique
  intro x _
  obtain ⟨y,i,h⟩ := Subgroup.mem_map.mp (e x.property)
  exact (show y = x from Subtype.ext h) ▸ i

end Alternating

end Cayley

end
end Xu
