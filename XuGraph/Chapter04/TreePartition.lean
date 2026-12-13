import XuGraph.Chapter04.ReleasedEdges

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k n : ℕ} {A : Fin k → Finset E}

def DisjointTrees (G : UGraph V E) (k : ℕ) :=
  ∃ T : Fin k → Finset E, (∀ i, G.SpanningTree (T i)) ∧
    ∀ i j, i ≠ j → Disjoint (T i) (T j)

variable [Fintype E]

def TreePartitionBound (G : UGraph V E) (k : ℕ) :=
  ∀ n (p : V → Fin n), Function.Surjective p → k * (n-1) ≤ (G.acrossParts p univ).card

theorem DisjointTrees.bound (a : G.DisjointTrees k) : G.TreePartitionBound k := by
  obtain ⟨T,t,d⟩ := a
  exact fun _ p s => G.packing_bound p s T t d

variable [Fintype V]

theorem TreePartitionBound.complement (h : G.TreePartitionBound k) (F : Finset E) :
    k * ((G.onEdges F).components - 1) ≤ Fᶜ.card := by
  let r := (G.onEdges F).related
  let p := (Finite.equivFin (Quotient r)) ∘ Quotient.mk r
  have s : Function.Surjective p := (Finite.equivFin _).surjective.comp Quotient.mk_surjective
  apply (h _ p s).trans
  apply card_le_card
  intro e m
  apply mem_compl.mpr
  intro u
  obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
  have q : G.ends e = s(x,y) := a.symm
  have eq : p x = p y := congrArg (Finite.equivFin (Quotient r))
    (Quotient.sound (s := r) (show (G.onEdges F).related.r x y from
      Relation.ReflTransGen.single ⟨⟨e,u⟩,q⟩))
  have w := (mem_filter.mp m).2
  simp [q,mono,eq] at w

namespace ForestPack

theorem Best.saturates (a : Best G A) (h : G.TreePartitionBound k) :
    k * G.order ≤ weight A + k := by
  have p := h.complement (released G A)
  have l := (G.onEdges (released G A)).components_pos
  have w := a.identity
  have d : k * ((G.onEdges (released G A)).components - 1) + k =
      k * (G.onEdges (released G A)).components := by
    rw [← Nat.mul_succ]
    congr 1
    omega
  omega

omit [Fintype E] in
theorem Valid.full_trees (v : Valid G A) (h : k * G.order ≤ weight A + k) :
    ∀ i, G.SpanningTree (A i) := by
  have b : ∀ i ∈ (univ : Finset (Fin k)), (A i).card + 1 ≤ G.order := by
    intro i _
    have a := (G.onEdges (A i)).forest_size.mp (v.1 i)
    rw [size,Fintype.card_coe] at a
    exact (Nat.add_le_add_left (G.onEdges (A i)).components_pos _).trans a.le
  have l : ∑ i, ((A i).card + 1) = ∑ _ : Fin k, G.order := by
    refine le_antisymm (sum_le_sum b) ?_
    simpa [sum_add_distrib,weight] using h
  exact fun i => G.tree_of_forest_size (v.1 i) ((sum_eq_sum_iff_of_le b).mp l i (mem_univ _))

end ForestPack

theorem tutte_nash_williams (G : UGraph V E) (k : ℕ) :
    G.DisjointTrees k ↔ G.TreePartitionBound k := by
  refine ⟨DisjointTrees.bound,fun h => ?_⟩
  obtain ⟨A,a⟩ := ForestPack.best_exists G k
  exact ⟨A,a.1.full_trees (a.saturates h),a.1.2⟩

end Xu.UGraph
