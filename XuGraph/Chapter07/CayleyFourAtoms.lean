import XuGraph.Chapter07.CayleyFour

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Four

theorem order : D.order = 24 := (Fintype.card_congr numbering).symm.trans (Fintype.card_fin _)

theorem degree : D.minDegree = 3 := (degree_card exclusion).trans sizes.1

theorem fdef : F = {element 0,element 1} := by rw [base.1,base.2.1];rfl

theorem out : D.fringe F = {element 2,element 3} := by
  ext x
  obtain ⟨i,rfl⟩ := numbering.surjective x
  change element i ∈ D.fringe F ↔ element i ∈ _
  rw [DGraph.mem_fringe,fdef]
  simp only [mem_insert,mem_singleton,distinct.eq_iff,or_and_right,exists_or,exists_eq_left,arcs]
  revert i
  decide +kernel

theorem incoming_four :
    D.reverse.fringe F = {element 5,element 8,element 10,element 14} := by
  ext x
  obtain ⟨i,rfl⟩ := numbering.surjective x
  change element i ∈ D.reverse.fringe F ↔ element i ∈ _
  rw [DGraph.mem_fringe,fdef]
  simp only [mem_insert,mem_singleton,distinct.eq_iff,or_and_right,exists_or,exists_eq_left,
    DGraph.reverse_arc,arcs]
  revert i
  decide +kernel

theorem degrees : (D.fringe F).card = 2 ∧ (D.reverse.fringe F).card = 4 := by
  rw [out,incoming_four]
  have f : ∀ i j : Fin 24, i ≠ j → element i ≠ element j := fun i j => distinct.ne
  simp [f 2 3 (by decide),f 5 8 (by decide),f 5 10 (by decide),f 5 14 (by decide),
    f 8 10 (by decide),f 8 14 (by decide),f 10 14 (by decide)]

theorem outside : (D.exterior F).card = 20 := by
  have h := D.fringe_card_sum F
  rw [sizes.2,degrees.1,order] at h
  omega

theorem gap : Chain.Gap D.step F (D.exterior F) :=
  DGraph.exterior_gap ⟨1,mem_insert_self _ _⟩ (card_pos.mp (by rw [outside];decide))

theorem connectivity : D.vertexConnectivity = 2 := by
  have b : F.card + (D.exterior F).card + D.vertexConnectivity ≤ D.order := gap.bound
  letI : Nontrivial Sym := ⟨1,a,fun u => exclusion (u.symm ▸ (show a ∈ S by simp [S]))⟩
  have l : (D.minDegree + 2) / 2 ≤ D.vertexConnectivity :=
    (DGraph.transit_lower (D := D) (simple exclusion) strong (transitive S)).1
  rw [degree] at l
  rw [sizes.2,outside,order] at b
  omega

theorem sides : D.KSides F (D.exterior F) :=
  ⟨gap,strong,by rw [sizes.2,outside,connectivity,order]⟩

theorem atoms : D.atomicNumber = 2 := by
  have h := sides.left_bound
  rw [sizes.2] at h
  obtain ⟨A,a⟩ := DGraph.Fragment.has_atom (D := D) (A := F) (.inl ⟨_,sides⟩)
  have l := a.1.degree_bound (show D.Simple from simple exclusion)
  rw [degree,connectivity,a.2] at l
  omega

theorem positive : D.PositiveAtom F := ⟨⟨_,sides⟩,sizes.2.trans atoms.symm⟩

theorem some_step {Γ : Type*} [Group Γ] [Fintype Γ] {R A : Finset Γ}
    (t : (digraph R).KAtom A) (i : 1 ∈ A) (e : 1 ∉ R) (n : 2 ≤ A.card) :
    ∃ s ∈ R, s ∈ A := by
  obtain ⟨s,h⟩ := (generators_nonempty t i e).mpr n
  exact ⟨s,mem_inter.mp h⟩

theorem fixed_pair {A : Finset Sym} (t : D.KAtom A) (i : (1 : Sym) ∈ A) : A = F := by
  have n : A.card = 2 := t.2.trans atoms
  obtain ⟨s,u,v⟩ := some_step t i exclusion n.ge
  have e : A = {1,s} := by
    apply Eq.symm
    refine eq_of_subset_of_card_le (insert_subset i (singleton_subset_iff.mpr v)) ?_
    have d : 1 ≠ s := fun e => exclusion (e.symm ▸ u)
    simp [n,d]
  have w : s*s ∈ A := (subgroup t i).mul_mem v v
  rw [e,mem_insert,mem_singleton] at w
  rw [S,mem_insert,mem_insert,mem_singleton] at u
  rcases u with rfl|rfl|rfl
  · exact e
  · rw [show b*b = element (next 2).2.1 by rw [← (table 2).2.1,base.2.2.1],← base.2.2.1,← base.1,distinct.eq_iff,distinct.eq_iff] at w
    exact False.elim ((by decide : ¬((next 2).2.1 = 0 ∨ (next 2).2.1 = 2)) w)
  rw [show c*c = element (next 3).2.2 by rw [← (table 3).2.2,base.2.2.2],← base.2.2.2,← base.1,distinct.eq_iff,distinct.eq_iff] at w
  exact False.elim ((by decide : ¬((next 3).2.2 = 0 ∨ (next 3).2.2 = 3)) w)

theorem no_negative (A : Finset Sym) : ¬D.NegativeAtom A := by
  intro u
  obtain ⟨B,⟨h,i⟩,_⟩ := (u.partition (transitive S)).incidence 1
  have r := fixed_pair (DGraph.atom_sign.mpr (.inr h)) i
  subst B
  have l := (DGraph.reverse_atom.mpr h).1.choose_spec.card
  rw [DGraph.reverse_vertex,connectivity,degrees.2] at l
  omega

end Four

end Cayley

end
end Xu
