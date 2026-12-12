import XuGraph.Chapter01.CycleCoefficients

namespace Xu.DGraph
open Spectrum Equiv Finset

variable {V E : Type*} (D : DGraph V E) (S : Finset V) (σ : Perm V)

abbrev ArcSelection := (x : S) → {e : E // D.ends e = (x.val,σ x.val)}

variable [Fintype V] [DecidableEq V]

theorem selection_regular (sub : σ.support ⊆ S) (f : D.ArcSelection S σ) :
    (∀ x : S, ∃! i : S, D.tail (f i).val = x.val) ∧
    (∀ x : S, ∃! i : S, D.head (f i).val = x.val) ∧
    (∀ i : S, D.head (f i).val ∈ S) ∧ Function.Injective (fun i => (f i).val) := by
  have out (x : S) : D.tail (f x).val = x.val := congrArg Prod.fst (f x).property
  have inn (x : S) : D.head (f x).val = σ x.val := congrArg Prod.snd (f x).property
  have inv (x : V) : σ x ∈ S ↔ x ∈ S := by
    by_cases fixed : σ x = x
    · rw [fixed]
    have m := Perm.mem_support.mpr fixed
    exact iff_of_true (sub (Perm.apply_mem_support.mpr m)) (sub m)
  refine ⟨fun x => ⟨x,out x,fun y h => Subtype.ext ((out y).symm.trans h)⟩,?_,
    fun i => (inn i).symm ▸ (inv i.val).mpr i.property,?_⟩
  · intro x
    let i : S := ⟨σ.symm x, (inv _).mp (by rw [apply_symm_apply];exact x.property)⟩
    have e : σ i.val = x := σ.apply_symm_apply x
    refine ⟨i,(inn i).trans e,fun y h => Subtype.ext (σ.injective ?_)⟩
    exact (inn y).symm.trans (h.trans e.symm)
  intro i j eq
  exact Subtype.ext ((out i).symm.trans ((congrArg D.tail eq).trans (out j)))

variable [Fintype E]

omit [Fintype V] in
theorem selection_count :
    Fintype.card (D.ArcSelection S σ) = ∏ i ∈ S, D.adjMatrix i (σ i) := by
  unfold ArcSelection
  rw [Fintype.card_pi,← prod_coe_sort S (fun i => D.adjMatrix i (σ i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype,card_filter]
  rfl

theorem directed_coefficient {k : ℕ} (le : k ≤ D.order) :
    (characteristic D.adjMatrix).coeff (D.order-k) =
      ∑ T ∈ powersetCard k univ, ∑ τ : Perm V with τ.support ⊆ T,
        ∑ _f : D.ArcSelection T τ, (-1:ℂ)^cycleCount T τ := by
  rw [order,cycle_coefficient D.adjMatrix le]
  apply sum_congr rfl
  intro T _
  rw [sum_filter]
  apply sum_congr rfl
  intro τ _
  rw [cycleWeight,sum_const,card_univ,nsmul_eq_mul,selection_count,Nat.cast_prod,mul_comm]

end Xu.DGraph
