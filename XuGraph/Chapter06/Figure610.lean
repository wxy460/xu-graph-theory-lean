import XuGraph.Chapter06.RegularCut
import XuGraph.Chapter06.ListTotal
import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter03.ForestPlanar

namespace Xu.UGraph.Figure610

theorem stars (n : ℕ) [NeZero n] :
    let G := starGraph (Fin n)
    G.Planar ∧ G.ClassOne ∧ G.maxDegree = n := by
  let G := starGraph (Fin n)
  have t : G.Tree := (tree_size _).mpr ⟨completeBipartite_connected _ _,by simp [size,order,add_comm]⟩
  have s : G.Simple := completeBipartite_simple _ _
  refine ⟨tree_planar t,(biclique_parts _ _).class_one s,le_antisymm ?_ ?_⟩
  · refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ ?_
    rintro (v|w) _
    · simp [starGraph,left_degree]
    simpa [G,starGraph,right_degree] using Nat.pos_of_ne_zero (NeZero.ne n)
  simpa [G,starGraph,left_degree] using G.degree_top (.inl ())

namespace D2
def edge : Fin 3 → Fin 3 × Fin 3 :=
  ![(0,1),(1,2),(2,0)]
def pos : Fin 3 → Grid.Point :=
  ![(170,23),(312,268),(28,268)]
def ink : Fin 3 → Fin 3 := ![0,2,1]
abbrev G := Grid.graph edge

set_option maxHeartbeats 2800000 in
theorem drawing : Grid.test edge pos := by decide +kernel

theorem classes : G.Planar ∧ G.ClassTwo ∧ G.maxDegree = 2 ∧ G.chiEdge = 3 := by
  have d : G.maxDegree = 2 := by decide +kernel
  have t := Simple.half_bound (Grid.simple drawing) (by rw [d]; decide +kernel)
  exact ⟨(Grid.straight drawing).planar,t,d,by rw [t.2,d]⟩

theorem colored : G.EdgeColoring 3 ink := by
  have ok : ∀ i j, i ≠ j → ink i = ink j →
      (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
      (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2 := by decide +kernel
  rintro i j ⟨ne,x,a,b⟩ t
  have h := ok i j ne t
  simp only [Inc,G,Grid.graph,Sym2.mem_iff] at a b
  grind
end D2

namespace D3
def edge : Fin 7 → Fin 5 × Fin 5 :=
  ![(0,1),(1,2),(2,0),(0,3),(3,4),(1,4),(2,4)]
def pos : Fin 5 → Grid.Point :=
  ![(170,23),(312,268),(28,268),(167,120),(174,196)]
def ink : Fin 7 → Fin 4 := ![0,2,1,2,3,1,0]
abbrev G := Grid.graph edge

set_option maxHeartbeats 2800000 in
theorem drawing : Grid.test edge pos := by decide +kernel

theorem classes : G.Planar ∧ G.ClassTwo ∧ G.maxDegree = 3 ∧ G.chiEdge = 4 := by
  have d : G.maxDegree = 3 := by decide +kernel
  have t := Simple.half_bound (Grid.simple drawing) (by rw [d]; decide +kernel)
  exact ⟨(Grid.straight drawing).planar,t,d,by rw [t.2,d]⟩

theorem colored : G.EdgeColoring 4 ink := by
  have ok : ∀ i j, i ≠ j → ink i = ink j →
      (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
      (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2 := by decide +kernel
  rintro i j ⟨ne,x,a,b⟩ t
  have h := ok i j ne t
  simp only [Inc,G,Grid.graph,Sym2.mem_iff] at a b
  grind
end D3

namespace D4
def edge : Fin 9 → Fin 5 × Fin 5 :=
  ![(0,1),(1,2),(2,0),(0,3),(3,4),(1,4),(2,4),(1,3),(2,3)]
def pos : Fin 5 → Grid.Point :=
  ![(170,23),(312,268),(28,268),(167,120),(174,196)]
def ink : Fin 9 → Fin 5 := ![0,2,1,2,4,3,0,1,3]
abbrev G := Grid.graph edge

set_option maxHeartbeats 2800000 in
theorem drawing : Grid.test edge pos := by decide +kernel

theorem classes : G.Planar ∧ G.ClassTwo ∧ G.maxDegree = 4 ∧ G.chiEdge = 5 := by
  have d : G.maxDegree = 4 := by decide +kernel
  have t := Simple.half_bound (Grid.simple drawing) (by rw [d]; decide +kernel)
  exact ⟨(Grid.straight drawing).planar,t,d,by rw [t.2,d]⟩

theorem colored : G.EdgeColoring 5 ink := by
  have ok : ∀ i j, i ≠ j → ink i = ink j →
      (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
      (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2 := by decide +kernel
  rintro i j ⟨ne,x,a,b⟩ t
  have h := ok i j ne t
  simp only [Inc,G,Grid.graph,Sym2.mem_iff] at a b
  grind
end D4

namespace D5
def edge : Fin 21 → Fin 9 × Fin 9 :=
  ![(0,1),(1,2),(2,0),(0,3),(0,4),(2,3),(2,6),(2,8),(1,4),
    (1,7),(1,8),(3,4),(4,7),(7,6),(6,3),(3,5),(4,5),(6,5),
    (7,5),(6,8),(7,8)]
def pos : Fin 9 → Grid.Point :=
  ![(171,24),(312,268),(28,268),(130,136),(208,134),(169,170),(130,205),(208,207),(170,234)]
def ink : Fin 21 → Fin 6 := ![0,2,1,2,3,3,4,0,1,3,4,0,4,2,1,4,2,0,1,3,5]
abbrev G := Grid.graph edge

set_option maxHeartbeats 2800000 in
theorem drawing : Grid.test edge pos := by decide +kernel

theorem classes : G.Planar ∧ G.ClassTwo ∧ G.maxDegree = 5 ∧ G.chiEdge = 6 := by
  have d : G.maxDegree = 5 := by decide +kernel
  have t := Simple.half_bound (Grid.simple drawing) (by rw [d]; decide +kernel)
  exact ⟨(Grid.straight drawing).planar,t,d,by rw [t.2,d]⟩

theorem colored : G.EdgeColoring 6 ink := by
  have ok : ∀ i j, i ≠ j → ink i = ink j →
      (edge i).1 ≠ (edge j).1 ∧ (edge i).1 ≠ (edge j).2 ∧
      (edge i).2 ≠ (edge j).1 ∧ (edge i).2 ≠ (edge j).2 := by decide +kernel
  rintro i j ⟨ne,x,a,b⟩ t
  have h := ok i j ne t
  simp only [Inc,G,Grid.graph,Sym2.mem_iff] at a b
  grind
end D5

end Xu.UGraph.Figure610
