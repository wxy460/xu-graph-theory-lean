import XuGraph.Chapter07.EvenNetworks
import XuGraph.Chapter07.SwapSquare
import XuGraph.Chapter07.CayleyUndirected

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

theorem network_excludes (e : a ≠ c) (f : b ≠ c) : 1 ∉ AN a b c := by
  intro h
  obtain ⟨i,q,w⟩ := an_mem.mp h
  have t := DFunLike.congr_fun (show (1 : Perm V) = _ from w) c
  have r : swap a b c = c := swap_apply_of_ne_of_ne e.symm f.symm
  rw [one_apply,mul_apply,swap_apply_left,← r] at t
  exact q ((swap a b).injective t)

theorem graph_excludes (d : a ≠ b) : 1 ∉ AG a b := by
  intro h
  obtain ⟨x,i,p,e,f,w⟩ := ag_mem.mp h
  have u := (Swaps.ne_one (show (swap a b).IsSwap from ⟨a,b,d,rfl⟩)
    (show swap a b ≠ swap x i from fun z => by
      rcases Swaps.same_endpoints d z with j|j
      · exact f j.2
      exact e j.1))
  exact u w.symm

theorem graph_inv (a b : V) : invSet (AG a b) = AG a b := by
  apply inverse_closed
  intro p h
  obtain ⟨i,e,f,q⟩ := graph_steps.mp h
  refine graph_steps.mpr ⟨i,e,f,?_⟩
  rw [Subgroup.coe_inv]
  rcases q with q|q <;> simp [q]

theorem network_inv (e : a ≠ c) (f : b ≠ c) : invSet (AN a b c) = AN a b c := by
  apply inverse_closed
  intro p h
  rw [network_steps e f,Subgroup.coe_inv]
  rcases (network_steps e f).mp h with q|q|⟨i,u,v,r,q⟩
  · exact Or.inr (Or.inl (by rw [q]))
  · exact Or.inl (by rw [q,inv_inv])
  have l : (swap a b).Disjoint (swap c i) := by
    intro x
    by_cases t : x = a
    · subst x; exact Or.inr (swap_apply_of_ne_of_ne e u)
    by_cases w : x = b
    · subst x; exact Or.inr (swap_apply_of_ne_of_ne f v)
    exact Or.inl (swap_apply_of_ne_of_ne t w)
  exact Or.inr (Or.inr ⟨i,u,v,r,by rw [q,mul_inv_rev,swap_inv,swap_inv,l.commute.eq]⟩)

theorem network_gen (d : a ≠ b) (c : V) : Generates (AN a b c) := by
  apply full
  apply star (g := swap a b) ⟨a,b,d,rfl⟩ c
  intro i e
  exact in_image (mul_mem_alternatingGroup_of_isSwap ⟨a,b,d,rfl⟩ ⟨c,i,e,rfl⟩)
    (an_mem.mpr ⟨i,e,rfl⟩)

def forward (a b : V) : Finset (alternatingGroup V) :=
  univ.filter fun p => ∃ i, a ≠ i ∧ b ≠ i ∧ p.val = swap a b * swap b i

theorem forward_sub (a b : V) : forward a b ⊆ AG a b := by
  intro p h
  obtain ⟨i,l,r,k⟩ := (mem_filter.mp h).2
  exact graph_steps.mpr ⟨i,l,r,.inl k⟩

theorem forward_generates (d : a ≠ b) : Generates (forward a b) := by
  apply full
  apply star (g := swap a b) ⟨a,b,d,rfl⟩ b
  intro i e
  by_cases t : a = i
  · subst i;rw [swap_comm b a,swap_mul_self];exact Subgroup.one_mem _
  exact in_image (mul_mem_alternatingGroup_of_isSwap ⟨a,b,d,rfl⟩ ⟨b,i,e,rfl⟩)
    (mem_filter.mpr ⟨mem_univ _,i,t,e,rfl⟩)

theorem graph_gen (d : a ≠ b) : Generates (AG a b) := by
  apply top_unique
  rw [← show Subgroup.closure (forward a b : Set (alternatingGroup V)) = ⊤ from forward_generates d]
  exact Subgroup.closure_mono (forward_sub a b)

end Alternating

end Cayley

end
end Xu
