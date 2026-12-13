import XuGraph.Chapter07.CayleyAbelian
import XuGraph.Chapter07.CayleyMinimal

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley

namespace Triangle
open Multiplicative
abbrev C := Multiplicative (Fin 3)
def a : C := ofAdd (1 : Fin 3)
def S : Finset C := {a}
def D := digraph S

theorem exclude : 1 ∉ S := by decide

theorem gen : Generates S := by
  let H := Subgroup.closure (S : Set C)
  have u : a ∈ H := Subgroup.subset_closure (show a ∈ S from mem_singleton_self _)
  apply top_unique
  intro x _
  obtain ⟨x,rfl⟩ := ofAdd.surjective x
  fin_cases x
  · exact H.one_mem
  · exact u
  exact H.mul_mem u u

theorem strong : D.Strong := (strong_iff S).mpr gen

theorem incomplete : ∃ x y, x ≠ y ∧ ¬D.Arc x y :=
  ⟨1,a*a,by decide,by rw [D,arc];decide⟩

theorem vertex : D.vertexConnectivity = 1 := by
  have q := DGraph.prime_connectivity (simple exclude) strong (transitive S)
    (show Nat.Prime D.order from Nat.prime_three)
  exact (q.1.trans q.2).trans ((degree_card exclude).trans (card_singleton _))

theorem singleton (x : C) : D.PositiveAtom {x} ∧ D.NegativeAtom {x} := by
  have h := DGraph.singleton_out strong (simple exclude) (DGraph.has_atom strong incomplete)
    (x := x) (((regular exclude x).1.trans (card_singleton _)).trans vertex.symm)
  exact abelian_signs (DGraph.atom_sign.mpr (.inl h))

theorem excludes_counterexample : D.KAtom {a} ∧ 1 ∉ ({a} : Finset C) ∧
    ¬ ∃ H : Subgroup C, (H : Set C) = ↑({a} : Finset C) := by
  refine ⟨DGraph.atom_sign.mpr (.inl (singleton a).1),exclude,?_⟩
  rintro ⟨H,e⟩
  have w : (1 : C) ∈ (H : Set C) := H.one_mem
  rw [e] at w
  exact exclude w

theorem empty_generators :
    D.KAtom {1} ∧ (S ∩ {1}) = ∅ ∧
      (Subgroup.closure (↑(S ∩ {1}) : Set C) : Set C) = {1} := by
  have t : S ∩ {1} = ∅ := by ext x;simp [exclude]
  refine ⟨DGraph.atom_sign.mpr (.inl (singleton 1).1),t,?_⟩
  rw [t,coe_empty,Subgroup.closure_empty]
  ext x
  exact Subgroup.mem_bot

end Triangle

end Cayley

end
end Xu
