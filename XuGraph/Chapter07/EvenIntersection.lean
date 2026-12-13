import XuGraph.Chapter07.EvenFigure

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Alternating
variable {V : Type*} [DecidableEq V] [Fintype V] {a b c i j : V}
  {S : Finset (alternatingGroup V)} {g h : Perm V}

def transposition (a b : V) := swap a b

omit [Fintype V] in
theorem acts (a b : V) : transposition a b a = b ∧ transposition a b b = a ∧
    ∀ i, i ≠ a → i ≠ b → transposition a b i = i :=
  ⟨swap_apply_left _ _,swap_apply_right _ _,fun _ e f => swap_apply_of_ne_of_ne e f⟩

def evenGroup (V : Type*) [Fintype V] [DecidableEq V] := alternatingGroup V

theorem even_iff : g ∈ evenGroup V ↔ sign g = 1 := mem_alternatingGroup

theorem half [Nontrivial V] : Nat.card (evenGroup V) = (Nat.card V).factorial / 2 :=
  nat_card_alternatingGroup (α := V)

theorem overlap (d : a ≠ b) (e : a ≠ c) (f : b ≠ c) :
    AN a b c ∩ AG a b = {rot a b c d f,(rot a b c d f)⁻¹} := by
  ext p
  rw [mem_inter,network_steps e f,mem_insert,mem_singleton]
  have l : p.val = swap a b * swap b c ↔ p = rot a b c d f := by
    change p.val = (rot a b c d f).val ↔ _
    exact Subtype.val_inj
  have m : p.val = (swap a b * swap b c)⁻¹ ↔ p = (rot a b c d f)⁻¹ := by
    change p.val = ((rot a b c d f)⁻¹).val ↔ _
    exact Subtype.val_inj
  rw [← l,← m,graph_steps]
  constructor
  · rintro ⟨q,h⟩
    rcases q with w|w|⟨i,r,s,k,w⟩
    · exact .inl w
    · exact .inr w
    have p0 : p ∈ AG a b := graph_steps.mpr h
    obtain ⟨x,j,t,_,_,z⟩ := ag_mem.mp p0
    have n : swap c i = swap x j := mul_left_cancel (w.symm.trans z)
    rcases Swaps.same_endpoints k n with u|u
    · exact (t.elim (fun v => e (v.symm.trans u.1.symm)) (fun v => f (v.symm.trans u.1.symm))).elim
    exact (t.elim (fun v => r (v.symm.trans u.2.symm)) (fun v => s (v.symm.trans u.2.symm))).elim
  intro h
  exact ⟨h.imp_right Or.inl,c,e,f,h⟩

theorem equal_degree (d : a ≠ b) (e : a ≠ c) (f : b ≠ c) :
    #(AN a b c) = #(AG a b) ↔ Fintype.card V = 3 := by
  have l := card_le_univ ({a,b,c} : Finset V)
  simp [d,e,f] at l
  rw [network_count d,graph_count d]
  omega

end Alternating

end Cayley

end
end Xu
