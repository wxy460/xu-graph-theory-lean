import XuGraph.Chapter07.FruchtTheorem
import XuGraph.Chapter07.CayleyFourAtoms
import XuGraph.Chapter07.CayleySix

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [Group Γ] {s : ℕ} {f : Fin s → Γ} {x y z : Γ} {i k : Fin s} {b c : Bool} {j d : ℕ}

def six (i : Fin 2) := if i = 0 then Six.a else Six.b

def four (i : Fin 3) := if i = 0 then Four.a else if i = 1 then Four.b else Four.c

theorem six_set : palette six = Six.S := by
  ext x
  simp only [palette,mem_image,mem_univ,true_and,Six.S,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [six]
  rintro (rfl|rfl)
  · exact ⟨0,rfl⟩
  exact ⟨1,rfl⟩

theorem four_set : palette four = Four.S := by
  ext x
  simp only [palette,mem_image,mem_univ,true_and,Four.S,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [four]
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem figure717 : (graph six).order = 66 ∧ (graph six).size = 72 ∧
    (graph six).Simple ∧ Nonempty (Aut six ≃* Six.Sym) := by
  have e : Fintype.card Six.Sym = 6 :=
    (Fintype.card_congr Six.numbering).symm.trans (Fintype.card_fin _)
  rw [(counts six).1,(counts six).2,e]
  exact ⟨rfl,rfl,simple _,⟨fruchtIso (by decide) (by rw [six_set];exact Six.gen)⟩⟩

theorem exercise : (graph four).order = 528 ∧ (graph four).size = 576 ∧
    (graph four).Simple ∧ Nonempty (Aut four ≃* Four.Sym) := by
  have e : Fintype.card Four.Sym = 24 :=
    (Fintype.card_congr Four.numbering).symm.trans (Fintype.card_fin _)
  rw [(counts four).1,(counts four).2,e]
  exact ⟨rfl,rfl,simple _,⟨fruchtIso (by decide) (by rw [four_set];exact Four.gen)⟩⟩

theorem six_arcs (i : Fin 6) (k : Fin 2) :
    Six.element i * six k = Six.element (Six.mul i ⟨k.val+1,by omega⟩) := by
  rw [Six.mul_eq]
  fin_cases k <;> rfl

def four_target (i : Fin 24) (k : Fin 3) : Fin 24 :=
  if k = 0 then (Four.next i).1 else if k = 1 then (Four.next i).2.1 else (Four.next i).2.2

theorem four_arcs (i : Fin 24) (k : Fin 3) :
    Four.element i * four k = Four.element (four_target i k) := by
  fin_cases k
  · exact (Four.table i).1
  · exact (Four.table i).2.1
  exact (Four.table i).2.2

end Frucht

end Cayley

end
end Xu
