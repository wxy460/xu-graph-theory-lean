import XuGraph.Chapter03.Triangulation
import XuGraph.Chapter02.CutSize

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
universe v
variable {V : Type*} {E F : Type v} {G : UGraph V E} {H : UGraph V F}

theorem simple_on (s : G.Simple) (S : Finset E) : (G.onEdges S).Simple :=
  ⟨fun e => s.1 e,fun _ _ q => Subtype.ext (s.2 q)⟩

variable [Fintype E]

theorem Spans.degree [Fintype F] [DecidableEq V] (h : G.Spans H) (x : V) :
    G.degree x ≤ H.degree x := by
  classical
  obtain ⟨j,k⟩ := h
  have b := sum_le_sum_of_subset (f := fun i => multiplicity x (H.ends i))
    (subset_univ (univ.image j))
  rwa [sum_image j.injective.injOn,show (∑ i, multiplicity x (H.ends (j i))) =
    G.degree x by simp only [k,UGraph.degree]] at b

theorem cut_bipartite (S : Set V) (ne : (G.cutFin S).Nonempty) :
    (G.onEdges (G.cutFin S)).Bipartite := by
  classical
  obtain ⟨e,m⟩ := ne
  obtain ⟨a,x,b,y,_⟩ := G.mem_cutFin.mp m
  refine ⟨fun v => decide (v ∈ S),?_,?_⟩
  · intro i
    cases i
    · exact ⟨b,decide_eq_false y⟩
    exact ⟨a,by simp [x]⟩
  rintro u v ⟨d,k⟩
  have n := (G.sides (S := S) (e := d.val) (x := u) (y := v) k).mp (G.mem_cutFin.mp d.property)
  simpa using n

variable [Fintype V]

theorem Planar.cut_bound (p : G.Planar) (s : G.Simple) (n : 3 ≤ G.order) (S : Set V) :
    (G.cutFin S).card + 4 ≤ 2 * G.order := by
  by_cases h : (G.cutFin S).Nonempty
  · have k := (p.onEdges _).bipartite_edges (simple_on s _) (cut_bipartite S h) n
    rwa [size,Fintype.card_coe] at k
  rw [not_nonempty_iff_eq_empty.mp h,card_empty];omega

omit [Fintype V] in
theorem Planar.internal_bound (p : G.Planar) (s : G.Simple) (S : Finset V) (n : 3 ≤ S.card) :
    (G.internalEdges S).card + 6 ≤ 3 * S.card := by
  let H := Subgraph.induced G.Inc (↑S) (card_pos.mp (by omega))
  have eq : H.edges = ↑(G.internalEdges S) := by
    ext e
    simp [H,Subgraph.induced,internalEdges]
  letI : Fintype H.verts := (inferInstance : Fintype ↥S)
  letI := Fintype.ofFinite H.edges
  have count : Fintype.card H.edges = (G.internalEdges S).card := by
    rw [← Nat.card_eq_fintype_card,eq,Nat.card_coe_set_eq,Set.ncard_coe_finset]
  have k : Fintype.card H.verts = S.card := Fintype.card_coe S
  have b := (p.restrict H).edges (restrict_simple s H) (show 3 ≤ Fintype.card H.verts by omega)
  rwa [size,order,k,count] at b

variable [DecidableEq V]

theorem erase_internal (s : G.Simple) (x : V) :
    (G.internalEdges (univ.erase x)).card + G.degree x = G.size := by
  have a : (G.internalEdges (univ.erase x)) = univ.filter (fun e => ¬G.Inc e x) := by
    ext e
    simp [internalEdges]
    grind
  rw [a,degree]
  simp_rw [G.mult_inc s.1]
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,add_comm,card_filter_add_card_filter_not,card_univ]
  rfl

theorem MaximalPlanar.degree_three (m : G.MaximalPlanar) (n : 4 ≤ G.order) (x : V) :
    3 ≤ G.degree x := by
  have a := m.edges (by omega)
  have k := m.2.1.internal_bound m.1 (univ.erase x) (by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    unfold order at n;omega)
  rw [card_erase_of_mem (mem_univ _),card_univ] at k
  have b := erase_internal m.1 x
  unfold order at n a
  omega

theorem Planar.three_degrees (p : G.Planar) (s : G.Simple) (n : 3 ≤ G.order)
    {x y z : V} (a : x ≠ y) (b : x ≠ z) (c : y ≠ z) :
    G.degree x + G.degree y + G.degree z ≤ 2 * G.order + 2 := by
  let S : Finset V := {x,y,z}
  have r := p.cut_bound s n S
  have k := G.cut_degree_sum S
  have t := G.internal_size S (by simp [S]) s
  have l : S.card = 3 := by simp [S,a,b,c]
  rw [l] at t
  have j : (∑ v ∈ S, G.degree v) = G.degree x + (G.degree y + G.degree z) := by
    simp [S,a,b,c]
  rw [j] at k
  omega

end
end Xu.UGraph
