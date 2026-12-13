import XuGraph.Chapter07.SwapIncidence

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable {ι : Type*} [Fintype ι] [Fintype V] {u v : ι → Perm V}

def fullStar (u : ι → Perm V) (A : Finset ι) := #(univ.filter fun x => incident u x = A)

def larger (A : Finset ι) := (univ.filter fun B : Finset ι => A ⊆ B).erase A

theorem divide (u : ι → Perm V) (A : Finset ι) :
    ∑ B ∈ larger A, fullStar u B + fullStar u A = #(common u A) := by
  unfold larger
  rw [sum_erase_add _ _ (by simp)]
  unfold fullStar
  rw [sum_card_fiberwise_eq_card_filter]
  simp [common]

theorem star_size (e : ∀ A, #(common u A) = #(common v A)) (A : Finset ι) :
    fullStar u A = fullStar v A := by
  suffices h : ∀ n : ℕ, ∀ B : Finset ι, Fintype.card ι - #B = n →
      fullStar u B = fullStar v B from h _ A rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B r
    have t := e B
    rw [← divide,← divide] at t
    have s : ∑ C ∈ larger B, fullStar u C = ∑ C ∈ larger B, fullStar v C := by
      refine sum_congr rfl fun C hc => ?_
      obtain ⟨d,c⟩ := mem_erase.mp hc
      have p := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨(mem_filter.mp c).2,d.symm⟩)
      have q := card_le_univ C
      exact ih _ (by omega : Fintype.card ι - #C < n) C rfl
    rw [s] at t
    exact Nat.add_left_cancel t

theorem relabel (e : ∀ A, #(common u A) = #(common v A)) :
    ∃ f : V ≃ V, ∀ x i, u i x ≠ x ↔ v i (f x) ≠ f x := by
  let g (A : Finset ι) : {x // incident u x = A} ≃ {x // incident v x = A} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact star_size e A)
  refine ⟨Equiv.ofFiberEquiv g,fun x i => ?_⟩
  rw [← incident_iff,← incident_iff,Equiv.ofFiberEquiv_map g]

end Swaps

end Cayley

end
end Xu
