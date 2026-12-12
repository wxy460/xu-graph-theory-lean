import XuGraph.Chapter01.StrongBounds
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Xu
open Finset Fintype
variable {V E I : Type*}

section
variable [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

def internalPairs (c : V → I) : Finset (V × V) :=
  univ.filter fun p => p.1 ≠ p.2 ∧ c p.1 = c p.2

theorem internal_count (c : V → I) (surj : Function.Surjective c) :
    #(internalPairs c) ≤ (card V - card I) * (card V - card I + 1) := by
  let A (i : I) := univ.filter (fun v => c v = i)
  let r (i : I) := #(A i) - 1
  have pos (i : I) : 1 ≤ #(A i) := by
    obtain ⟨u,eq⟩ := surj i
    exact Finset.card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have total : ∑ i, #(A i) = card V := by
    simp [A,sum_card_fiberwise_eq_card_filter]
  have sum_r : ∑ i, r i = card V - card I := by
    have one : ∑ i, (r i + 1) = card V := by
      rw [← total]
      exact sum_congr rfl (fun i _ => Nat.sub_add_cancel (pos i))
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one] at one
    omega
  have row (x : V) :
      (∑ y : V, if x ≠ y ∧ c x = c y then 1 else 0) = r (c x) := by
    have eq : univ.filter (fun y => x ≠ y ∧ c x = c y) = (A (c x)).erase x := by
      ext y
      simp [A,eq_comm]
    rw [← card_filter,eq,card_erase_of_mem (show x ∈ A (c x) from mem_filter.mpr ⟨mem_univ _,rfl⟩)]
  calc
    #(internalPairs c) = ∑ x, r (c x) := by
      rw [internalPairs,card_filter,Fintype.sum_prod_type]
      exact sum_congr rfl fun x _ => row x
    _ = ∑ i, #(A i) * r i := by
      rw [← sum_fiberwise univ c]
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ _x ∈ A i, r i := sum_congr rfl (fun x hx => congrArg r (mem_filter.mp hx).2)
        _ = _ := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ i, r i * (card V - card I + 1) := by
      refine sum_le_sum fun i hi => ?_
      have le := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) hi
      rw [sum_r] at le
      have : #(A i) ≤ card V - card I + 1 := by unfold r at le;omega
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ this
    _ = _ := by rw [← sum_mul,sum_r]

end
namespace UGraph

theorem symmetric_simple (G : UGraph V E) (h : G.Simple) : G.symmetric.Simple := by
  have eq (e : E) (b : Bool) : s(G.symmetric.tail (e,b),G.symmetric.head (e,b)) = G.ends e :=
    G.symmetric_ends e b
  have loop (a : E × Bool) : ¬G.symmetric.Loop a := by
    obtain ⟨e,b⟩ := a
    intro bad
    apply h.1 e
    unfold Loop
    rw [← eq e b]
    exact bad
  refine ⟨loop,?_⟩
  rintro ⟨e,b⟩ ⟨f,c⟩ same
  have ef : e = f := by
    apply h.2
    rw [← eq e b,← eq f c]
    unfold DGraph.tail DGraph.head
    rw [same]
  subst f
  have ne : (G.ends e).out.1 ≠ (G.ends e).out.2 := loop (e,false)
  cases b <;> cases c <;> simp [symmetric,Prod.ext_iff,ne,Ne.symm ne] at same ⊢

theorem component_bound [Fintype V] [Fintype E] (G : UGraph V E) (h : G.Simple) :
    2 * G.size ≤ (G.order - G.components) * (G.order - G.components + 1) := by
  classical
  let c := Quotient.mk G.related
  have sub : univ.image G.symmetric.ends ⊆ internalPairs c := by
    intro p hp
    obtain ⟨⟨e,b⟩,_,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_univ _,(G.symmetric_simple h).1 _,
      Quotient.sound (s := G.related) (Relation.ReflTransGen.single ⟨e,(G.symmetric_ends e b).symm⟩)⟩
  have le := (card_le_card sub).trans (internal_count c Quotient.mk_surjective)
  rw [card_image_of_injective _ (G.symmetric_simple h).2,card_univ,
    Fintype.card_prod,Fintype.card_bool,mul_comm] at le
  simpa only [components,order,size,Nat.card_eq_fintype_card] using le

end UGraph
namespace DGraph
variable [Fintype V] [Fintype E] (D : DGraph V E)

theorem strong_component_bound (h : D.Simple) :
    2 * D.size ≤ D.order * (D.order-1) +
      (D.order - D.strongComponents) * (D.order - D.strongComponents + 1) := by
  classical
  let c := Quotient.mk D.strongRel
  let A := univ.image D.ends
  let B := A.image Prod.swap
  have good (p : V × V) (hp : p ∈ A) : p.1 ≠ p.2 ∧ D.Arc p.1 p.2 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    exact ⟨h.1 a,a,rfl⟩
  have union : A ∪ B ⊆ (univ : Finset V).offDiag := by
    intro p hp
    refine mem_offDiag.mpr ⟨mem_univ _,mem_univ _,?_⟩
    rcases mem_union.mp hp with hp|hp
    · exact (good _ hp).1
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (good q hq).1.symm
  have both : A ∩ B ⊆ internalPairs c := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_inter.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_univ _,(good _ ha).1,
      Quotient.sound (s := D.strongRel) ⟨.single (good _ ha).2,.single (good q hq).2⟩⟩
  have le := Nat.add_le_add (card_le_card union)
    ((card_le_card both).trans (internal_count c Quotient.mk_surjective))
  have ca : #A = D.size := by rw [show A = _ from rfl,card_image_of_injective _ h.2,card_univ];rfl
  have cb : #B = #A := card_image_of_injective _ Prod.swap_injective
  rw [card_union_add_card_inter,cb,ca,offDiag_card,card_univ] at le
  simpa only [strongComponents,order,Nat.card_eq_fintype_card,two_mul,Nat.mul_sub,Nat.mul_one] using le

theorem strong_of_components (h : D.Simple) (dense : (D.order-1)^2 < D.size) : D.Strong := by
  by_contra bad
  have ne : D.strongComponents ≠ 1 := mt D.strong_iff_one.mpr bad
  have pos : 0 < D.strongComponents := by
    letI := D.vertices.map (Quotient.mk D.strongRel)
    exact Nat.card_pos
  have hi : D.strongComponents ≤ D.order := by
    simpa only [strongComponents,order,Nat.card_eq_fintype_card] using
      Nat.card_le_card_of_surjective (Quotient.mk D.strongRel) Quotient.mk_surjective
  have a := D.strong_component_bound h
  have b := Nat.mul_le_mul (show D.order - D.strongComponents ≤ D.order - 2 by omega)
    (show D.order - D.strongComponents + 1 ≤ D.order - 1 by omega)
  have eq : D.order * (D.order - 1) + (D.order - 2) * (D.order - 1) = 2 * (D.order - 1)^2 := by
    rw [← add_mul,show D.order + (D.order - 2) = 2 * (D.order - 1) by omega]
    ring
  omega

end DGraph
end Xu
