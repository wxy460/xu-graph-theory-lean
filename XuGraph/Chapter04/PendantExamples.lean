import XuGraph.Chapter04.IndexedCuts

namespace Xu.PendantExamples
open Finset
set_option maxHeartbeats 1400000

def loops : DGraph Bool (Fin 3) :=
  ⟨inferInstance,![(false,false),(false,true),(true,true)]⟩

theorem loop_counter : loops.underlying.Connected ∧
    ∀ x y, x ≠ y → Chain.eta loops.underlying.step x y <
      min (loops.underlying.degree x) (loops.underlying.degree y) := by
  constructor
  · apply loops.connected_underlying.mp
    intro a b
    cases a <;> cases b
    · exact .refl
    · exact .single (.inl ⟨1,rfl⟩)
    · exact .single (.inr ⟨1,rfl⟩)
    exact .refl
  intro x y d
  have b : ∀ a b, a ≠ b → loops.acrossCount {a} <
      min (loops.underlying.degree a) (loops.underlying.degree b) := by decide +kernel
  refine lt_of_le_of_lt (loops.underlying.eta_cut (S := ↑({x} : Finset Bool)) (by simp)
    (by simp [Ne.symm d])) ?_
  rw [loops.across_fin]
  exact b x y d

def triangles : DGraph (Fin 7) (Fin 8) :=
  ⟨inferInstance,![(0,1),(0,4),(1,2),(2,3),(3,1),(4,5),(5,6),(6,4)]⟩

def wing (v : Fin 7) : Finset (Fin 7) := if v < 4 then {0,4,5,6} else {0,1,2,3}

theorem fixed_counter : triangles.underlying.Connected ∧ triangles.underlying.Simple ∧
    ∀ v, v ≠ 0 → Chain.eta triangles.underlying.step 0 v <
      min (triangles.underlying.degree 0) (triangles.underlying.degree v) := by
  refine ⟨triangles.connected_underlying.mp ?_,?_,?_⟩
  · apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel
  · constructor
    · unfold UGraph.Loop
      decide +kernel
    intro a b m
    have z : ∀ i j, (triangles.tail i = triangles.tail j ∧ triangles.head i = triangles.head j ∨
      triangles.tail i = triangles.head j ∧ triangles.head i = triangles.tail j) → i = j := by
      decide +kernel
    exact z a b (Sym2.eq_iff.mp m)
  have c : ∀ v : Fin 7, v ≠ 0 → 0 ∈ wing v ∧ v ∉ wing v ∧ triangles.acrossCount (wing v) <
      min (triangles.underlying.degree 0) (triangles.underlying.degree v) := by decide +kernel
  intro v d
  obtain ⟨a,b,t⟩ := c v d
  rw [← triangles.across_fin] at t
  exact lt_of_le_of_lt (triangles.underlying.eta_cut (S := ↑(wing v)) a b) t

end Xu.PendantExamples
