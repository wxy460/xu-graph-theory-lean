import XuGraph.Chapter07.FruchtIsomorphism
import XuGraph.Chapter07.PetersenGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [Group Γ] {s : ℕ} {f : Fin s → Γ} {x y z : Γ} {i k : Fin s} {b c : Bool} {j d : ℕ}

universe u

def twoIso (Γ : Type u) [Group Γ] [Fintype Γ] (h : Fintype.card Γ ≤ 2) :
    Γ ≃* Equiv.Perm Γ := by
  have e : Fintype.card Γ = Fintype.card (Equiv.Perm Γ) := by
    rw [Fintype.card_perm]
    have t := Fintype.card_pos (α := Γ)
    interval_cases k : Fintype.card Γ <;> rfl
  exact MulEquiv.ofBijective (phi Γ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨phi_inj Γ,e⟩)

theorem generates_all (Γ : Type*) [Group Γ] [Fintype Γ] :
    Generates ((univ : Finset Γ).erase 1) := by
  apply top_unique
  intro x _
  by_cases i : x = 1
  · exact i.symm ▸ Subgroup.one_mem _
  exact Subgroup.subset_closure (show x ∈ (univ : Finset Γ).erase 1 from
    mem_erase.mpr ⟨i,mem_univ _⟩)

def indexing (S : Finset Γ) (i : Fin S.card) : Γ := (S.equivFin.symm i).val

omit [Group Γ] in
theorem indexed (S : Finset Γ) : palette (indexing S) = S := by
  ext x
  rw [palette,mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact (S.equivFin.symm i).property
  intro m
  exact ⟨S.equivFin ⟨x,m⟩,mem_univ _,congrArg Subtype.val (S.equivFin.symm_apply_apply _)⟩

theorem realizes (S : Finset Γ) [Finite Γ] (g : Generates S) (n : 2 ≤ S.card) :
    (graph (indexing S)).Simple ∧ Nonempty ((graph (indexing S)).pointGroup ≃* Γ) :=
  ⟨simple _,⟨fruchtIso n (by rwa [indexed])⟩⟩

theorem frucht (Γ : Type u) [Group Γ] [Finite Γ] :
    ∃ (V E : Type u) (G : UGraph V E),
      G.FiniteGraph ∧ G.Simple ∧ Nonempty (G.pointGroup ≃* Γ) := by
  letI := Fintype.ofFinite Γ
  by_cases h : Fintype.card Γ ≤ 2
  · let G := UGraph.asGraph (⊤ : SimpleGraph Γ)
    have t : G.Complete :=
      ⟨UGraph.asGraph_simple _,fun x y d => (UGraph.asGraph_adj _ x y).mpr d⟩
    exact ⟨_,_,G,⟨inferInstance,inferInstance⟩,t.1,⟨(UGraph.completeGroupIso t).trans
      (twoIso Γ h).symm⟩⟩
  let S := (univ : Finset Γ).erase 1
  have n : 2 ≤ S.card := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  exact ⟨_,_,graph (indexing S),⟨inferInstance,inferInstance⟩,realizes S (generates_all Γ) n⟩

end Frucht

end Cayley

end
end Xu
