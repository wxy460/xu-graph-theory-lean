import XuGraph.Chapter07.AtomOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E} {A B C F₀ T S U : Finset V} [Fintype E]

theorem reverse_edge (D : DGraph V E) : D.reverse.edgeConnectivity = D.edgeConnectivity := by
  unfold edgeConnectivity
  apply congrArg sInf
  ext n
  constructor
  · rintro ⟨X,⟨a,b⟩,h⟩
    exact ⟨Xᶜ,⟨b,by simpa⟩,by rw [D.complement_out,← D.reverse_out,h]⟩
  rintro ⟨X,⟨a,b⟩,h⟩
  exact ⟨Xᶜ,⟨b,by simpa⟩,by rw [D.reverse_out,D.complement_in,h]⟩

def PositiveLFragment (D : DGraph V E) [Fintype E] (A : Finset V) :=
  D.Strong ∧ D.LambdaCut A

def NegativeLFragment (D : DGraph V E) [Fintype E] (A : Finset V) :=
  D.reverse.PositiveLFragment A

def LFragment (D : DGraph V E) [Fintype E] (A : Finset V) :=
  D.PositiveLFragment A ∨ D.NegativeLFragment A

def lambdaNumber (D : DGraph V E) [Fintype E] :=
  sInf {n | ∃ A, D.LFragment A ∧ A.card = n}

def LAtom (D : DGraph V E) [Fintype E] (A : Finset V) :=
  D.LFragment A ∧ A.card = D.lambdaNumber

def PositiveLAtom (D : DGraph V E) [Fintype E] (A : Finset V) :=
  D.PositiveLFragment A ∧ A.card = D.lambdaNumber

def NegativeLAtom (D : DGraph V E) [Fintype E] (A : Finset V) :=
  D.NegativeLFragment A ∧ A.card = D.lambdaNumber

theorem negative_lambda : D.NegativeLFragment A ↔
    D.Strong ∧ D.DirectedCut A ∧ D.inSize A = D.edgeConnectivity := by
  rw [NegativeLFragment,PositiveLFragment,reverse_strong,LambdaCut,reverse_out,reverse_edge]
  rfl

theorem reverse_lfragment : D.reverse.LFragment A ↔ D.LFragment A := or_comm

theorem reverse_lambdaNumber (D : DGraph V E) :
    D.reverse.lambdaNumber = D.lambdaNumber := by
  unfold lambdaNumber
  simp_rw [reverse_lfragment]

theorem reverse_latom : D.reverse.PositiveLAtom A ↔ D.NegativeLAtom A := by
  rw [PositiveLAtom,reverse_lambdaNumber]
  rfl

theorem latom_sign : D.LAtom A ↔ D.PositiveLAtom A ∨ D.NegativeLAtom A := or_and_right

theorem LFragment.nonempty (a : D.LFragment A) : A.Nonempty :=
  coe_nonempty.mp (a.elim (fun h => h.2.1.1) (fun h => h.2.1.1))

theorem LFragment.outside (a : D.LFragment A) : ∃ y, y ∉ A :=
  a.elim (fun h => h.2.1.2) (fun h => h.2.1.2)

theorem LFragment.bound (a : D.LFragment A) : D.lambdaNumber ≤ A.card :=
  Nat.sInf_le (s := {n | ∃ A, D.LFragment A ∧ A.card = n}) ⟨A,a,rfl⟩

variable [Fintype V]

theorem PositiveLFragment.complement (a : D.PositiveLFragment A) :
    D.NegativeLFragment Aᶜ := by
  obtain ⟨h,⟨u,v⟩,e⟩ := a
  rw [negative_lambda,coe_compl,complement_in,DirectedCut,compl_compl]
  exact ⟨h,⟨v,u⟩,e⟩

theorem LFragment.complement (a : D.LFragment A) : D.LFragment Aᶜ := by
  rcases a with h|h
  · exact .inr h.complement
  exact .inl (PositiveLFragment.complement (D := D.reverse) h)

theorem LAtom.half (a : D.LAtom A) : 2*A.card ≤ D.order := by
  have e := a.1.complement.bound
  rw [card_compl,← a.2] at e
  have := card_le_univ A
  unfold order
  omega

theorem has_latom [Nontrivial V] (h : D.Strong) : ∃ A, D.LAtom A := by
  obtain ⟨S,k⟩ := D.lambda_exists
  have q : D.PositiveLFragment S.toFinset := ⟨h,by rw [Set.coe_toFinset];exact k⟩
  exact Nat.sInf_mem (s := {n | ∃ A, D.LFragment A ∧ A.card = n}) ⟨_,_,Or.inl q,rfl⟩

omit [Fintype V] in
theorem PositiveLFragment.intersection (a : D.PositiveLFragment A) (b : D.PositiveLFragment B)
    (i : (A ∩ B).Nonempty) (j : ∃ y, y ∉ A ∪ B) :
    D.PositiveLFragment (A ∩ B) ∧ D.PositiveLFragment (A ∪ B) := by
  obtain ⟨x,k⟩ := i
  obtain ⟨y,l⟩ := j
  have m := mem_union.mpr (Or.inl (mem_inter.mp k).1 : x ∈ A ∨ x ∈ B)
  have n : y ∉ A ∩ B := fun v => l (mem_union.mpr (.inl (mem_inter.mp v).1))
  have t := D.submodular_out A B
  rw [← coe_inter,← coe_union,a.2.2,b.2.2] at t
  have u := D.edge_le (S := ↑(A ∩ B)) k n
  have v := D.edge_le (S := ↑(A ∪ B)) m l
  exact ⟨⟨a.1,⟨⟨_,k⟩,⟨_,n⟩⟩,by omega⟩,⟨a.1,⟨⟨_,m⟩,⟨_,l⟩⟩,by omega⟩⟩

theorem PositiveLAtom.disjoint (a : D.PositiveLAtom A) (b : D.PositiveLAtom B) (d : A ≠ B) :
    Disjoint A B := by
  apply disjoint_left.mpr
  intro x i j
  have w : (A ∩ B).Nonempty := ⟨x,mem_inter.mpr ⟨i,j⟩⟩
  have h := card_pos.mpr w
  have r := (latom_sign.mpr (.inl a)).half
  have q := (latom_sign.mpr (.inl b)).half
  have l := card_union_add_card_inter A B
  unfold order at r q
  have s : ∃ y, y ∉ A ∪ B := by
    by_contra! e
    rw [eq_univ_of_forall e,card_univ] at l
    omega
  have f : D.LFragment (A ∩ B) := .inl (a.1.intersection b.1 w s).1
  have u := eq_of_subset_of_card_le inter_subset_left (a.2.le.trans f.bound)
  have v := eq_of_subset_of_card_le inter_subset_right (b.2.le.trans f.bound)
  exact d (u.symm.trans v)

theorem NegativeLAtom.disjoint (a : D.NegativeLAtom A) (b : D.NegativeLAtom B) (d : A ≠ B) :
    Disjoint A B :=
  (reverse_latom.mpr a).disjoint (reverse_latom.mpr b) d

end DGraph

end
end Xu
