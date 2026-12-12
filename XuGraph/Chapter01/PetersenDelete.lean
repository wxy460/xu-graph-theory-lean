import XuGraph.Chapter01.PetersenHamilton

namespace Xu
open Finset
open scoped Classical
namespace UGraph
variable {V E : Type*} [Fintype V] (G : UGraph V E)

theorem deletion_order (S : Set V) : G.componentsWithout S + S.ncard ≤ Fintype.card V := by
  have le : G.componentsWithout S ≤ (Sᶜ : Set V).ncard := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_le_card_of_surjective (Quotient.mk (G.outsideSet S)) Quotient.mk_surjective
  have total := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at total
  omega

theorem deletion_positive (S : Set V) (small : S.ncard < Fintype.card V) :
    0 < G.componentsWithout S := by
  have total := Set.ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at total
  have pos : 0 < (Sᶜ : Set V).ncard := by omega
  obtain ⟨x,m⟩ := Set.nonempty_of_ncard_ne_zero pos.ne'
  letI : Nonempty (Quotient (G.outsideSet S)) := ⟨Quotient.mk _ ⟨x,m⟩⟩
  exact Nat.card_pos

theorem bound_avoiding {S : Set V} {x y : V} (m : x ∈ S) (p : G.Walk y y)
    (len : p.length+1 = Fintype.card V) (nd : p.vertices.tail.Nodup) (no : x ∉ p.vertices.tail) :
    G.componentsWithout S ≤ S.ncard-1 + (if y ∈ S then 0 else 1) := by
  have eq : p.vertices.tail.toFinset = univ.erase x := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro z mz
      exact mem_erase.mpr ⟨fun e => no (e ▸ List.mem_toFinset.mp mz),mem_univ _⟩
    rw [card_erase_of_mem (mem_univ _),List.toFinset_card_of_nodup nd,
      List.length_tail,p.length_vertices,Nat.add_sub_cancel,card_univ,← len]
    omega
  letI := Fintype.ofFinite (Quotient (G.outsideSet S))
  have full : p.vertices.toFinset.biUnion (G.partAt S) = univ := by
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | _ v =>
      have mem : v.val ∈ p.vertices.tail.toFinset := by
        rw [eq]
        exact mem_erase.mpr ⟨fun e => v.property (e.symm ▸ m),mem_univ _⟩
      refine mem_biUnion.mpr ⟨v.val,List.mem_toFinset.mpr
        (List.mem_of_mem_tail (List.mem_toFinset.mp mem)),?_⟩
      rw [partAt,dif_pos v.property]
      exact mem_singleton_self _
  have b := G.count_along S p nd
  have inter : p.vertices.tail.toFinset ∩ S.toFinset = S.toFinset.erase x := by
    rw [eq]
    ext v
    simp
  rw [full,card_univ,inter,card_erase_of_mem (Set.mem_toFinset.mpr m)] at b
  rw [componentsWithout,Nat.card_eq_fintype_card,Set.ncard_eq_toFinset_card']
  exact b

end UGraph
namespace Hamilton

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
theorem pet_avoiding : ∀ x y, y ≠ x → search petNeighbors y 9 y [x] = true := by
  decide +kernel

theorem pet_bound {S : Set (Bool × Fin 5)} {x y : Bool × Fin 5} (m : x ∈ S) (ne : y ≠ x) :
    petersen.componentsWithout S ≤ S.ncard-1 + (if y ∈ S then 0 else 1) := by
  obtain ⟨p,l,nd,dis⟩ := (search_iff (R := petersen.step) pet_adj y 9 y [x]).mp
    (pet_avoiding x y ne)
  exact petersen.bound_avoiding m p (by rw [l];decide) nd (fun k => dis k List.mem_cons_self)

theorem petersen_deletion (S : Set (Bool × Fin 5)) (ne : S.Nonempty) :
    petersen.componentsWithout S ≤ S.ncard ∧
    (S.ncard ≤ 2 → petersen.componentsWithout S = 1) ∧
    (S.ncard = 3 → petersen.componentsWithout S ≤ 2) ∧
    (S.ncard = 4 → petersen.componentsWithout S ≤ 3) ∧
    (5 ≤ S.ncard → petersen.componentsWithout S ≤ 5) := by
  have n : Fintype.card (Bool × Fin 5) = 10 := by decide
  have le := petersen.deletion_order S
  have lower := petersen.deletion_positive S
  have pos := (Set.ncard_pos S.toFinite).mpr ne
  obtain ⟨x,m⟩ := ne
  obtain ⟨z,nz⟩ := exists_ne x
  have weak := pet_bound m nz
  have sharp (large : 1 < S.ncard) : petersen.componentsWithout S ≤ S.ncard-1 := by
    obtain ⟨y,my,ny⟩ := (Set.one_lt_ncard_iff_nontrivial.mp large).exists_ne x
    have r := pet_bound m ny
    rwa [if_pos my,Nat.add_zero] at r
  split at weak <;> exact ⟨by omega,fun a => by
    have b := lower (by omega);by_cases c : 1 < S.ncard
    · have := sharp c;omega
    omega,fun a => by have := sharp (by omega);omega,
      fun a => by have := sharp (by omega);omega,fun a => by omega⟩

end Hamilton
end Xu
