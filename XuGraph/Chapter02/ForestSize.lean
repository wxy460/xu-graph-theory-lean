import XuGraph.Chapter02.ForestCuts
import XuGraph.Chapter01.IncidenceRank

namespace Xu
open Matrix
variable {V E : Type*}

namespace DGraph
variable (D : DGraph V E)

theorem component_count_underlying : D.underlying.components = D.components := by
  have eq : D.underlying.related = D.related := by
    apply Setoid.ext
    intro x y
    change Relation.ReflTransGen D.underlying.Adj x y ↔ Relation.ReflTransGen D.Adj x y
    rw [show D.underlying.Adj = D.Adj from
      funext fun i => funext fun j => propext (D.underlying_adj _ _)]
  rw [UGraph.components,components,eq]

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem single_in_range (e : E) :
    Pi.single e (1 : ℝ) ∈ LinearMap.range D.realIncidenceᵀ.mulVecLin ↔
    D.underlying.Essential e := by
  classical
  have cross (S : Set V) (i : E) :
      i ∈ D.underlying.cut S ↔ ¬(D.tail i ∈ S ↔ D.head i ∈ S) :=
    D.underlying.sides rfl
  constructor
  · rintro ⟨f,h⟩
    have diff (i) : f (D.tail i) - f (D.head i) = (Pi.single e 1 : E → ℝ) i := by
      rw [← D.incidence_difference,← mulVecLin_apply,h]
    let S := {x | f x = f (D.tail e)}
    refine ⟨S,Set.ext fun i => ?_⟩
    rw [cross,Set.mem_singleton_iff]
    have d := diff i
    by_cases eq : i = e
    · subst i
      rw [Pi.single_eq_same] at d
      simp only [S,Set.mem_setOf_eq,iff_true,eq_self,true_iff]
      exact fun k => one_ne_zero (d.symm.trans (sub_eq_zero.mpr k.symm))
    rw [Pi.single_eq_of_ne eq,sub_eq_zero] at d
    simp [S,d,eq]
  rintro ⟨S,h⟩
  let f : V → ℝ := fun x => if (x ∈ S ↔ D.tail e ∈ S) then 1 else 0
  refine ⟨f,funext fun i => ?_⟩
  rw [mulVecLin_apply,incidence_difference]
  have side := cross S i
  rw [h,Set.mem_singleton_iff] at side
  by_cases eq : i = e
  · subst i
    have ne := (side.mp rfl)
    have different : ¬(D.head e ∈ S ↔ D.tail e ∈ S) := fun p => ne p.symm
    simp [f,different]
  have same := not_not.mp (mt side.mpr eq)
  simp [f,same,Pi.single_eq_of_ne eq]

variable [Fintype E]

omit [DecidableEq E] in
theorem forest_rank : D.underlying.Forest ↔ D.realIncidence.rank = D.size := by
  classical
  rw [← rank_transpose,rank,D.underlying.forest_iff_essential]
  let M := D.realIncidenceᵀ.mulVecLin
  have dim : Module.finrank ℝ (E → ℝ) = D.size := Module.finrank_pi ℝ
  constructor
  · intro h
    have top : LinearMap.range M = ⊤ := by
      apply top_unique
      rw [← (Pi.basisFun ℝ E).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [Pi.basisFun_apply]
      exact (D.single_in_range i).mpr (h i)
    change Module.finrank ℝ (LinearMap.range M) = D.size
    rw [top,finrank_top,dim]
  intro eq e
  have top : LinearMap.range M = ⊤ :=
    Submodule.eq_top_of_finrank_eq (eq.trans dim.symm)
  apply (D.single_in_range e).mp
  change _ ∈ LinearMap.range M
  rw [top]
  exact Submodule.mem_top

end DGraph

namespace UGraph
variable (G : UGraph V E) [Fintype V] [Fintype E]

theorem component_lower : G.order ≤ G.size + G.components := by
  classical
  let D := G.orient (fun _ => false)
  have eq : D.underlying = G := G.orient_valid _
  have rank := D.incidence_rank
  rw [← D.component_count_underlying,eq] at rank
  exact rank.ge.trans (Nat.add_le_add_right D.realIncidence.rank_le_card_width _)

theorem forest_size : G.Forest ↔ G.size + G.components = G.order := by
  classical
  let D := G.orient (fun _ => false)
  have eq : D.underlying = G := G.orient_valid _
  have rank := D.incidence_rank
  have iff := D.forest_rank
  rw [← D.component_count_underlying,eq] at rank
  rw [eq] at iff
  change D.realIncidence.rank + G.components = G.order at rank
  change G.Forest ↔ D.realIncidence.rank = G.size at iff
  rw [iff,← rank,Nat.add_right_cancel_iff,eq_comm]

theorem tree_size : G.Tree ↔ G.Connected ∧ G.size + 1 = G.order := by
  rw [Tree,G.forest_size]
  exact and_congr_right fun h => by rw [G.connected_iff_one.mp h]

theorem tree_edge_deletion :
    G.Tree ↔ G.Connected ∧ ∀ e, (G.deletedEdge e).components = 2 := by
  classical
  constructor
  · rintro ⟨conn,h⟩
    refine ⟨conn,fun e => ?_⟩
    have forest : (G.deletedEdge e).Forest := by
      apply (G.deletedEdge e).forest_iff_essential.mpr
      intro i
      obtain ⟨S,cut⟩ := G.forest_iff_essential.mp h i.val
      refine ⟨S,Set.ext fun j => ?_⟩
      change j.val ∈ G.cut S ↔ j = i
      rw [cut,Set.mem_singleton_iff,Subtype.val_inj]
    have eq := (G.deletedEdge e).forest_size.mp forest
    have eq' := G.tree_size.mp ⟨conn,h⟩
    have pos : 0 < G.size := Fintype.card_pos_iff.mpr ⟨e⟩
    have size : (G.deletedEdge e).size = G.size - 1 := by
      change Fintype.card {i : E // ¬ i = e} = Fintype.card E - 1
      rw [Fintype.card_subtype_compl]
      simp
    change (G.deletedEdge e).size + (G.deletedEdge e).components = G.order at eq
    omega
  rintro ⟨conn,del⟩
  refine ⟨conn,G.forest_iff_essential.mpr fun e => G.bridge_cut ?_⟩
  rw [Bridge,G.connected_iff_one.mp conn,del]
  decide

end UGraph
end Xu
