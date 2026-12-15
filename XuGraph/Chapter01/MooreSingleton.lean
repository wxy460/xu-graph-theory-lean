import XuGraph.Chapter01.MoorePetersen

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace MooreUnique

variable {V E : Type*} {G : UGraph V E} {x y z a b c : V} {d : ℕ}

open UGraph.HoffmanSingleton

abbrev Label := Bool × F × F

def tag (q : Label) : Point :=
  ⟨(if q.1 then 25 else 0) + 5*q.2.1.val + q.2.2.val,by
    have a := q.2.1.isLt
    have b := q.2.2.isLt
    split <;> omega⟩

theorem tag_bijective : Function.Bijective tag := by
  rw [Fintype.bijective_iff_injective_and_card]
  unfold Function.Injective
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem tag_edges :
    (∀ i j x y, graph.Adj (tag (false,i,x)) (tag (false,j,y)) ↔ i = j ∧ Rim x y) ∧
    (∀ i j x y, graph.Adj (tag (true,i,x)) (tag (true,j,y)) ↔ i = j ∧ Across x y) ∧
    (∀ i j x y, graph.Adj (tag (false,i,x)) (tag (true,j,y)) ↔ x + i*j = y) := by
  simp only [formula]
  decide +kernel

namespace Pair

variable [Fintype V] {f : V → Bool} (C : Pair G f 5)

def fifty : Label → V
  | (false,i,x) => C.A (C.rows i) x
  | (true,j,y) => C.B (C.columns j) y

theorem fifty_injective : Function.Injective C.fifty := by
  rintro ⟨u,i,x⟩ ⟨v,j,y⟩ e
  cases u <;> cases v <;> simp only [fifty,Prod.mk.injEq,true_and,Bool.false_eq_true,
    Bool.true_eq_false,false_and] at e ⊢
  · obtain ⟨a,b⟩ := C.injA _ _ _ _ e
    exact ⟨C.rows.injective a,b⟩
  · exact C.diff _ _ _ _ e
  · exact C.diff _ _ _ _ e.symm
  obtain ⟨a,b⟩ := C.injB _ _ _ _ e
  exact ⟨C.columns.injective a,b⟩

theorem fifty_edges (x y : Label) :
    G.Adj (C.fifty x) (C.fifty y) ↔ graph.Adj (tag x) (tag y) := by
  obtain ⟨u,i,x⟩ := x
  obtain ⟨v,j,y⟩ := y
  cases u <;> cases v <;> simp only [fifty]
  · rw [C.edgeA,Equiv.apply_eq_iff_eq,tag_edges.1]
  · rw [C.bridge,C.product,tag_edges.2.2]
  · exact (show _ ↔ G.Adj (C.A (C.rows j) y) (C.B (C.columns i) x) from
      ⟨G.adj_symm,G.adj_symm⟩).trans (((C.bridge _ _ _ _).trans (by
        rw [C.product]
        exact (tag_edges.2.2 j i y x).symm)).trans ⟨graph.adj_symm,graph.adj_symm⟩)
  rw [C.edgeB,Equiv.apply_eq_iff_eq,tag_edges.2.1]

end Pair

theorem unique7 [Fintype V] [Fintype E] [DecidableEq V] (h : G.Moore 7 2) :
    G.Isomorphic UGraph.HoffmanSingleton.graph := by
  have r := rules h (by decide)
  obtain ⟨f,⟨C⟩⟩ := form_pair r (Or.inr rfl)
  refine iso_labels r.simple (UGraph.asGraph_simple raw) C.fifty tag ?_ tag_bijective C.fifty_edges
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨C.fifty_injective,by rw [r.size];decide⟩

end MooreUnique

end
end Xu
