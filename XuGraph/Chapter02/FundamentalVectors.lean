import XuGraph.Chapter02.PivotRows

namespace Xu
open Finset Matrix
variable {V E : Type*} {T : Finset E} {f : E → ℝ}

theorem SignedSupport.neg (s : SignedSupport T f) : SignedSupport T (-f) := by
  refine ⟨fun e m => ?_,fun e n => by simp [s.2 _ n]⟩
  rcases s.1 _ m with a|a <;> simp [a]

theorem SignedSupport.normalize {U : Submodule ℝ (E → ℝ)} (s : SignedSupport T f) (h : f ∈ U)
    {e : E} (m : e ∈ T) : ∃ g ∈ U, SignedSupport T g ∧ g e = 1 ∧ (g = f ∨ g = -f) := by
  rcases s.1 _ m with a|a
  · exact ⟨f,h,s,a,.inl rfl⟩
  exact ⟨-f,U.neg_mem h,s.neg,by simp [a],.inr rfl⟩

namespace DGraph
variable (D : DGraph V E) [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {F : Finset E}

def FundamentalBond (F : Finset E) (e : E) (B : Finset E) :=
  e ∈ F ∧ D.underlying.Bond B ∧ B ⊆ insert e Fᶜ

def FundamentalCycle (F : Finset E) (e : E) (C : Finset E) :=
  e ∉ F ∧ Chain.CycleEdges D.underlying.step C ∧ C ⊆ insert e F

def BondRow (F : Finset E) (e : E) (g : E → ℝ) :=
  g ∈ D.cutSpace ∧ g e = 1 ∧ ∃ B, D.FundamentalBond F e B ∧ SignedSupport B g

def CycleRow (F : Finset E) (e : E) (g : E → ℝ) :=
  g ∈ D.cycleSpace ∧ g e = 1 ∧ ∃ C, D.FundamentalCycle F e C ∧ SignedSupport C g ∧
    ∃ x, ∃ p : D.underlying.Walk x x, p.IsCycle ∧ (g = D.signedWalk p ∨ g = -D.signedWalk p)

theorem bond_row (h : D.underlying.SpanningForest F) (i : F) :
    ∃ g, D.BondRow F i g := by
  obtain ⟨B,⟨b,sub⟩,_⟩ := D.underlying.fundamental_bond h i.property
  have m := D.underlying.bond_insertion h b sub
  obtain ⟨f,v,s⟩ := D.signed_cut b.1.1
  obtain ⟨g,w,t,n,_⟩ := s.normalize (D.mem_cutSpace.mpr v) m
  exact ⟨g,w,n,B,⟨i.property,b,sub⟩,t⟩

theorem cycle_row (h : D.underlying.SpanningForest F) (j : ↥(Fᶜ : Finset E)) :
    ∃ g, D.CycleRow F j g := by
  have out := mem_compl.mp j.property
  obtain ⟨C,⟨c,sub⟩,_⟩ := D.underlying.fundamental_cycle h out
  have m := D.underlying.cycle_insertion h.1 c sub
  obtain ⟨x,p,t,k⟩ := c
  have s : SignedSupport C (D.signedWalk p) :=
    ⟨fun _ a => D.signed_on p t.2.2 ((k _).mp a),fun _ n => D.signed_outside p (mt (k _).mpr n)⟩
  obtain ⟨g,w,v,n,eq⟩ := s.normalize (D.closed_vector p) m
  exact ⟨g,w,n,C,⟨out,⟨x,p,t,k⟩,sub⟩,v,x,p,t,eq⟩

noncomputable def bondMatrix (h : D.underlying.SpanningForest F) : Matrix F E ℝ :=
  Matrix.of fun i => Classical.choose (D.bond_row h i)

noncomputable def cycleMatrix (h : D.underlying.SpanningForest F) : Matrix (↥(Fᶜ : Finset E)) E ℝ :=
  Matrix.of fun j => Classical.choose (D.cycle_row h j)

variable (h : D.underlying.SpanningForest F)

theorem bond_rows (i : F) : D.BondRow F i ((D.bondMatrix h).row i) :=
  Classical.choose_spec (D.bond_row h i)

theorem cycle_rows (j : ↥(Fᶜ : Finset E)) : D.CycleRow F j ((D.cycleMatrix h).row j) :=
  Classical.choose_spec (D.cycle_row h j)

theorem bond_identity : IdentityBlock (D.bondMatrix h) := by
  intro i j
  obtain ⟨_,a,B,⟨_,_,s⟩,sign⟩ := D.bond_rows h i
  split
  next eq => subst j;exact a
  next ne =>
    exact sign.2 j.val fun m => (mem_insert.mp (s m)).elim
      (fun eq => ne (Subtype.ext eq.symm)) (fun out => mem_compl.mp out j.property)

theorem cycle_identity : IdentityBlock (D.cycleMatrix h) := by
  intro i j
  obtain ⟨_,a,C,⟨_,_,s⟩,sign,_⟩ := D.cycle_rows h i
  split
  next eq => subst j;exact a
  next ne =>
    exact sign.2 j.val fun m => (mem_insert.mp (s m)).elim
      (fun eq => ne (Subtype.ext eq.symm)) (mem_compl.mp j.property)

theorem bond_basis : BasisMatrix (D.bondMatrix h) D.cutSpace := by
  apply BasisMatrix.of_dimension (D.bond_identity h).independent (fun i => (D.bond_rows h i).1)
  have c := D.underlying.spanning_size h
  rw [D.component_count_underlying] at c
  change F.card + D.components = D.order at c
  rw [D.cut_dimension,Fintype.card_coe]
  omega

theorem cycle_basis : BasisMatrix (D.cycleMatrix h) D.cycleSpace := by
  apply BasisMatrix.of_dimension (D.cycle_identity h).independent (fun i => (D.cycle_rows h i).1)
  have c := D.underlying.cycle_rank_count h
  rw [UGraph.cycleRank,D.component_count_underlying] at c
  rw [D.cycle_dimension,Fintype.card_coe]
  exact c

theorem edge_basis : BasisMatrix (stack (D.bondMatrix h) (D.cycleMatrix h)) ⊤ :=
  (D.bond_basis h).stacked (D.cycle_basis h) D.direct_sum

theorem basis_blocks :
    (stack (D.bondMatrix h) (D.cycleMatrix h)).submatrix id
      (Sum.elim (fun i : F => i.val) (fun j : ↥(Fᶜ : Finset E) => j.val)) =
      Matrix.fromBlocks 1 (columnsOn (D.bondMatrix h) Fᶜ) (columnsOn (D.cycleMatrix h) F) 1 :=
  (D.bond_identity h).block_form (D.cycle_identity h)

end DGraph
end Xu
