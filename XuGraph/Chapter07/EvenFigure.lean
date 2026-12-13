import XuGraph.Chapter07.EvenLabels

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

namespace Figure721

theorem little : AN (0 : Fin 3) 1 2 = {r,r⁻¹} ∧ AG (0 : Fin 3) 1 = {r,r⁻¹} := by
  have l : ∀ i : Fin 3, 0 ≠ i → 1 ≠ i → i = 2 := by decide
  constructor
  · ext p
    rw [network_steps (by decide) (by decide),mem_insert,mem_singleton]
    change p.val = r.val ∨ p.val = (r⁻¹).val ∨ _ ↔ _
    simp only [Subtype.val_inj]
    exact ⟨fun h => h.elim Or.inl fun t => t.elim Or.inr fun ⟨i,a,b,c,_⟩ =>
      (c (l i a b).symm).elim,fun h => h.imp_right Or.inl⟩
  ext p
  rw [graph_steps,mem_insert,mem_singleton]
  constructor
  · rintro ⟨i,d,e,w⟩
    rw [l _ d e] at w
    exact w.imp Subtype.ext Subtype.ext
  rintro (rfl|rfl)
  · exact ⟨2,by decide,by decide,.inl rfl⟩
  exact ⟨2,by decide,by decide,.inr rfl⟩

theorem net : AN (0 : Fin 4) 1 2 = {u,u⁻¹,t} := by
  have l : ∀ i : Fin 4, 0 ≠ i → 1 ≠ i → 2 ≠ i → i = 3 := by decide
  ext p
  rw [network_steps (by decide) (by decide),mem_insert,mem_insert,mem_singleton]
  constructor
  · rintro (q|q|⟨i,a,b,c,q⟩)
    · exact Or.inl (Subtype.ext q)
    · exact Or.inr (Or.inl (Subtype.ext q))
    rw [l _ a b c] at q
    exact Or.inr (Or.inr (Subtype.ext q))
  rintro (rfl|rfl|rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  exact Or.inr (Or.inr ⟨3,by decide,by decide,by decide,rfl⟩)

theorem gr : AG (0 : Fin 4) 1 = {u,u⁻¹,v,v⁻¹} := by
  have l : ∀ i : Fin 4, 0 ≠ i → 1 ≠ i → i = 2 ∨ i = 3 := by decide
  ext p
  rw [graph_steps,mem_insert,mem_insert,mem_insert,mem_singleton,← or_assoc]
  constructor
  · rintro ⟨i,d,e,w⟩
    rcases l i d e with rfl|rfl
    · exact Or.inl (w.imp Subtype.ext Subtype.ext)
    exact Or.inr (w.imp Subtype.ext Subtype.ext)
  rintro ((rfl|rfl)|rfl|rfl)
  · exact ⟨2,by decide,by decide,.inl rfl⟩
  · exact ⟨2,by decide,by decide,.inr rfl⟩
  · exact ⟨3,by decide,by decide,.inl rfl⟩
  exact ⟨3,by decide,by decide,.inr rfl⟩

theorem check_three (i j : Fin 3) : (digraph (AN (0 : Fin 3) 1 2)).Arc (small i) (small j) ↔ i ≠ j := by
  rw [little.1,outgoing]
  simp only [mem_insert,mem_singleton,exists_eq_or_imp,exists_eq_left,(triangle i).1,(triangle i).2,
    three.1.eq_iff]
  revert i j
  decide +kernel

theorem check_an (i j : Fin 12) : (digraph (AN (0 : Fin 4) 1 2)).Arc (name i) (name j) ↔
    j = next i 0 ∨ j = next i 1 ∨ j = next i 2 := by
  have a : name i * u = _ := products i 0
  have b : name i * u⁻¹ = _ := products i 1
  have c : name i * t = _ := products i 2
  rw [net,outgoing]
  simp [a,b,c,four.1.eq_iff]

theorem check_ag (i j : Fin 12) : (digraph (AG (0 : Fin 4) 1)).Arc (name i) (name j) ↔
    j = next i 0 ∨ j = next i 1 ∨ j = next i 3 ∨ j = next i 4 := by
  have a : name i * u = _ := products i 0
  have b : name i * u⁻¹ = _ := products i 1
  have c : name i * v = _ := products i 3
  have d : name i * v⁻¹ = _ := products i 4
  rw [gr,outgoing]
  simp [a,b,c,d,four.1.eq_iff]

end Figure721

end Alternating

end Cayley

end
end Xu
