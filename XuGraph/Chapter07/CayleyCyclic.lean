import XuGraph.Chapter07.CayleyColor
import XuGraph.Chapter07.CirculantExamples

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

section Add
variable {A : Type*} [AddGroup A]
open Multiplicative

def addSteps (S : Finset A) := S.map (ofAdd.toEmbedding)

omit [AddGroup A] in
theorem mem_add {S : Finset A} {x : A} : ofAdd x ∈ addSteps S ↔ x ∈ S :=
  mem_map' ofAdd.toEmbedding

theorem add_identity {S : Finset A} (h : 0 ∉ S) : 1 ∉ addSteps S :=
  fun i => h (mem_add.mp i)

theorem add_arc (S : Finset A) (x y : A) :
    (digraph (addSteps S)).Arc (ofAdd x) (ofAdd y) ↔ -x+y ∈ S :=
  (arc _ _ _).trans mem_add

theorem add_closed {S : Finset A} (h : ∀ x, -x ∈ S ↔ x ∈ S) :
    invSet (addSteps S) = addSteps S := by
  ext a
  obtain ⟨x,rfl⟩ := ofAdd.surjective a
  rw [mem_invSet,mem_add]
  exact (mem_add (x := -x)).trans (h x)
end Add

section Cyclic
open Multiplicative
variable [NeZero n] {R : Finset (Fin n)}

theorem cyclic_arc (R : Finset (Fin n)) (x y : Fin n) : (Circulant.directed R).Arc x y ↔
    (digraph (addSteps R)).Arc (ofAdd x) (ofAdd y) := by
  rw [Circulant.arc,add_arc,sub_eq_add_neg,add_comm]

theorem cyclic_iso (h : 0 ∉ R) :
    (Circulant.directed R).Isomorphic (digraph (addSteps R)) :=
  (DGraph.iso_iff (Circulant.simple h).2 (no_parallel _)).mpr ⟨ofAdd,cyclic_arc R⟩

theorem steps_sym (R : Finset (Fin n)) : invSet (addSteps (Circulant.steps R)) =
    addSteps (Circulant.steps R) := by
  apply add_closed
  intro x
  simp [Circulant.steps,neg_eq_iff_eq_neg,or_comm]

theorem steps_exclude (h : 0 ∉ R) : 1 ∉ addSteps (Circulant.steps R) :=
  add_identity (by simp [Circulant.steps,h])

theorem cyclic_graph (h : 0 ∉ R) :
    (Circulant.undirected R h).Isomorphic
      (undirected (addSteps (Circulant.steps R)) (steps_exclude h) (steps_sym R)) := by
  apply (UGraph.iso_iff (Circulant.simple_graph h).2 (UGraph.asGraph_simple _).2).mpr
  refine ⟨ofAdd,fun x y => ?_⟩
  rw [Circulant.graph_arcs h,cyclic_arc,UGraph.asGraph_adj]
  rfl

theorem unit_edges (n : ℕ) (x y : Fin (n+3)) :
    ((digraph (addSteps ({1} : Finset (Fin (n+3))))).Arc (ofAdd x) (ofAdd y) ↔
      (DGraph.cycleGraph (n+2)).Arc x y) ∧
    ((digraph (addSteps (Circulant.steps ({1} : Finset (Fin (n+3)))))).Arc (ofAdd x) (ofAdd y) ↔
      (UGraph.cycleGraph (n+2)).Adj x y) := by
  have h : 0 ∉ ({1} : Finset (Fin (n+3))) := by simp
  rw [← cyclic_arc,← cyclic_arc,← Circulant.graph_arcs h,Circulant.unit_adj,Circulant.unit_arc]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem unit_pair : (digraph (addSteps ({1} : Finset (Fin 2)))).Complete := by
  refine ⟨simple (add_identity (by decide)),fun x y d => ?_⟩
  obtain ⟨i,rfl⟩ := ofAdd.surjective x
  obtain ⟨j,rfl⟩ := ofAdd.surjective y
  rw [add_arc]
  exact (by decide +kernel : ∀ x y : Fin 2, x ≠ y → -x+y ∈ ({1} : Finset _)) i j
    (fun e => d (congrArg ofAdd e))
end Cyclic

end Cayley

end
end Xu
