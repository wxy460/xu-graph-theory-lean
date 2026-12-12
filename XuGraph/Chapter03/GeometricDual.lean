import XuGraph.Chapter03.DualForests

namespace Xu.UGraph.Representation
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

section FiniteGraph
variable [Finite V] [Finite E]

def dual : UGraph R.Face E :=
  ⟨⟨R.exterior⟩,fun e => s(R.firstFace e,R.secondFace e)⟩

theorem dual_loop (e : E) : R.dual.Loop e ↔ G.Bridge e :=
  Sym2.mk_isDiag_iff.trans (R.same_face e)

theorem dual_inc (e : E) (U : R.Face) : R.dual.Inc e U ↔ e ∈ R.boundary U :=
  Sym2.mem_iff.trans (R.sides e U).symm

theorem dual_cross (S : Set R.Face) (e : E) :
    e ∈ R.dual.cut S ↔ ¬ (R.firstFace e ∈ S ↔ R.secondFace e ∈ S) :=
  R.dual.sides (show R.dual.ends e = s(R.firstFace e,R.secondFace e) from rfl)

theorem dual_order [Fintype R.Face] : R.dual.order = R.faceCount :=
  Nat.card_eq_fintype_card.symm

end FiniteGraph

variable [Finite V] [Fintype E]

theorem dual_size : R.dual.size = G.size := rfl

theorem dual_degree [DecidableEq R.Face] (U : R.Face) :
    R.dual.degree U = R.faceDegree U := by
  rw [R.degree_count,degree]
  apply Finset.sum_congr rfl
  intro e _
  by_cases a : R.firstFace e = U <;> by_cases b : R.secondFace e = U <;>
    simp [multiplicity,dual,incidence,a,b]

theorem dual_cut_cycle_aux (S : Set R.Face) (p : S.Nonempty) (q : Sᶜ.Nonempty)
    {F : Finset E} (j : ∀ i, i ∈ R.dual.cut S → i ∈ F) :
    ∃ C ⊆ F, Chain.CycleEdges G.step C := by
  obtain ⟨U,m⟩ := p
  obtain ⟨W,n⟩ := q
  have a : W ∉ S := n
  refine R.potential_cycle (fun f => if f ∈ S then 1 else 0)
    (U := U) (W := W) (by simp [m,a]) (fun i g => ?_)
  simp only [not_not.mp (mt (R.dual_cross S i).mpr (mt (j i) g))]

theorem dual_connected : R.dual.Connected := by
  apply R.dual.connected_iff_cut.mpr
  intro S p q
  by_contra h
  obtain ⟨C,a,c⟩ := R.dual_cut_cycle_aux S p q (F := ∅) (fun i m => (h ⟨i,m⟩).elim)
  obtain ⟨e,b⟩ := c.nonempty
  exact Finset.notMem_empty e (a b)

theorem dual_cut_cycle {B : Finset E} (d : R.dual.IsCut B) :
    ∃ C ⊆ B, Chain.CycleEdges G.step C := by
  obtain ⟨⟨S,t⟩,e,m⟩ := d
  obtain ⟨u,a,v,b,_⟩ := (t e).mp m
  exact R.dual_cut_cycle_aux S ⟨u,a⟩ ⟨v,b⟩ (fun i => (t i).mpr)

end
end Xu.UGraph.Representation

namespace Xu.UGraph.Representation
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
  [Fintype V] [Fintype E] {C : Finset E}

theorem cycle_dual_cut (c : Chain.CycleEdges G.step C) : R.dual.IsCut C := by
  let T := (R.onEdges C).exterior
  refine ⟨⟨{U | R.projection C U = T},fun e => ?_⟩,c.nonempty⟩
  rw [R.dual_cross,← R.projection_diff c]
  simp only [mem_setOf_eq]
  apply not_congr
  constructor
  · intro r;rw [r]
  intro j
  by_cases k : R.projection C (R.firstFace e) = T
  · exact k.trans (j.mp k).symm
  exact (R.interior_unique c).unique k (mt j.mpr k)

theorem cycle_bond : G.DualOn R.dual := by
  intro B
  constructor
  · intro h
    refine ⟨R.cycle_dual_cut h,fun S i a => ?_⟩
    obtain ⟨C,m,c⟩ := R.dual_cut_cycle a
    have b := G.cycle_subset_eq h (m.trans i) c
    exact Finset.Subset.antisymm i (b ▸ m)
  intro b
  obtain ⟨C,m,c⟩ := R.dual_cut_cycle b.1
  exact b.2 C m (R.cycle_dual_cut c) ▸ c

theorem bond_cycle (B : Finset E) : G.Bond B ↔ Chain.CycleEdges R.dual.step B := by
  letI := R.faces_finite
  exact (R.cycle_bond.symm B).symm

end Xu.UGraph.Representation
