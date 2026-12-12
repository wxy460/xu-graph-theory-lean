import XuGraph.Chapter03.Grinberg
import XuGraph.Chapter03.PlaneDegrees

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E]

namespace Representation
variable (R : G.PlaneGraph) [Fintype R.Face] {C : Finset E}

theorem odd_faces_side (h : G.HamiltonEdges C) (o : Odd G.order)
    (W : (R.onEdges C).Face) : Odd #{U ∈ R.sideFaces W | Odd (R.faceDegree U)} := by
  rw [← odd_sum_iff_odd_card_odd, R.side_degree_sum h]
  exact (even_two_mul _).add_odd o

theorem even_odd_faces : Even #{U : R.Face | Odd (R.faceDegree U)} := by
  rw [← even_sum_iff_even_card_odd, R.face_degree_sum]
  exact even_two_mul _

theorem odd_hamilton_faces (h : Chain.Hamiltonian G.step) (o : Odd G.order) :
    Even #{U : R.Face | Odd (R.faceDegree U)} ∧ 2 ≤ #{U : R.Face | Odd (R.faceDegree U)} := by
  obtain ⟨C,c⟩ := hamilton_edges_iff.mp h
  have pos := (R.odd_faces_side c o (R.onEdges C).exterior).pos
  have b := card_le_card (filter_subset_filter (fun U => Odd (R.faceDegree U))
    (subset_univ (R.sideFaces (R.onEdges C).exterior)))
  have v := R.even_odd_faces
  refine ⟨v,?_⟩
  rw [Nat.even_iff] at v
  omega

end Representation

variable [DecidableEq V]

theorem Planar.two_dominating (p : G.Planar) (s : G.Simple) (n : 5 ≤ G.order)
    {x y : V} (a : x ≠ y) (d : G.degree x = G.order - 1) (e : G.degree y = G.order - 1)
    {z : V} (b : x ≠ z) (c : y ≠ z) : G.degree z ≤ 4 := by
  have t := p.three_degrees s (by omega) a b c
  omega

theorem Planar.dominating_bound (p : G.Planar) (s : G.Simple) (n : 5 < G.order) :
    #{x | G.degree x = G.order - 1} ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,a,b,c⟩ := two_lt_card.mp h
  have d := p.two_dominating s (by omega) a (mem_filter.mp hx).2 (mem_filter.mp hy).2 b c
  have f := (mem_filter.mp hz).2
  omega

end
end Xu.UGraph
