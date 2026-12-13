import XuGraph.Chapter03.PrismPlanarity
import XuGraph.Chapter03.SmallDegrees
import XuGraph.Chapter03.PlaneSubgraph

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} [Fintype V]

theorem ThreeConnected.robust_all (t : G.ThreeConnected) : G.Robust univ := by
  refine ⟨⟨G.vertices.some,trivial⟩,G.joined_of_reach id G.Adj (fun _ => trivial)
    (fun x _ => ⟨x,rfl⟩) (fun _ _ e => e) t.2.1,fun x => ?_⟩
  rw [← compl_eq_univ_diff]
  exact t.2.2.1 x

theorem ThreeConnected.third (t : G.ThreeConnected) (x : V) :
    ∃ a b c, G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a,d,u⟩ := t.robust_all.neighbor (by have := t.1;omega) x
  let m : ∃ v, v ≠ a := ⟨x,d⟩
  let y : {v // v ≠ a} := ⟨x,d⟩
  have n : 3 ≤ (G.dropVertex a m).order := by have := G.drop_order a m;have := t.1;omega
  have h := t.drop_robust a m
  obtain ⟨b,k,w⟩ := h.neighbor n y
  obtain ⟨c,l,z⟩ := h.second_neighbor n k
  exact ⟨a,b,c,u,(G.drop_adj a m _ _).mp w,(G.drop_adj a m _ _).mp z,b.property.symm,
    c.property.symm,fun h => l (Subtype.ext h.symm)⟩

variable [Fintype E] [DecidableEq V]

theorem ThreeConnected.degree_lower (t : G.ThreeConnected) (s : G.Simple) (x : V) :
    3 ≤ G.degree x := by
  obtain ⟨a,b,c,p,q,r,i,j,k⟩ := t.third x
  have l : ({a,b,c} : Set V) ⊆ {v | G.Adj x v} := by
    rintro v (rfl|rfl|rfl) <;> assumption
  rw [← neighbor_count s]
  exact le_trans (by simp [ncard_insert_of_notMem,i,j,k]) (ncard_le_ncard l)

namespace Representation

def Polyhedral (_R : G.PlaneGraph) := G.Simple ∧ G.ThreeConnected

def Plato (R : G.PlaneGraph) (h k : ℕ) :=
  R.Polyhedral ∧ G.Regular k ∧ ∀ U, R.faceDegree U = h

variable {R : G.PlaneGraph}

omit [DecidableEq V] in
theorem Polyhedral.euler (m : R.Polyhedral) : G.order + R.faceCount = G.size + 2 :=
  R.euler m.2.2.1

theorem Polyhedral.vertex (m : R.Polyhedral) (x : V) : 3 ≤ G.degree x :=
  m.2.degree_lower m.1 x

theorem Polyhedral.vertex_lower (m : R.Polyhedral) : 3 * G.order ≤ 2 * G.size := by
  have a := Finset.sum_le_sum (s := Finset.univ) (fun v _ => m.vertex v)
  rw [G.handshaking,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_comm] at a
  exact a

omit [DecidableEq V] in
theorem Polyhedral.face (m : R.Polyhedral) (U : R.Face) : 3 ≤ R.faceDegree U :=
  ENat.coe_le_coe.mp ((girth_simple m.1).trans
    (R.girth_le_degree (R.robust_faces m.1 (by have := m.2.1;omega) m.2.robust_all) U))

omit [DecidableEq V] in
theorem Polyhedral.face_upper (_m : R.Polyhedral) (a : ∀ U, 6 ≤ R.faceDegree U) :
    3 * R.faceCount ≤ G.size := by
  have t := R.face_lower_sum a
  omega

omit [DecidableEq V] in
theorem Polyhedral.small_face (m : R.Polyhedral) : ∃ U, 3 ≤ R.faceDegree U ∧ R.faceDegree U ≤ 5 := by
  classical
  by_contra! a
  have := m.face_upper (fun U => a U (m.face U))
  have := m.vertex_lower
  have := m.euler
  omega

omit [DecidableEq V] in
theorem Polyhedral.six_edges (m : R.Polyhedral) : 6 ≤ G.size := by
  classical
  have := m.vertex_lower
  have := m.2.1
  omega

omit [DecidableEq V] in
theorem Polyhedral.not_seven (m : R.Polyhedral) : G.size ≠ 7 := by
  classical
  have u := m.vertex_lower
  have h := m.2.1
  have p := R.edge_bound m.1 (by omega)
  omega

omit [DecidableEq V] in
theorem Polyhedral.universal (m : R.Polyhedral) (h : ∀ x y, x ≠ y → G.Adj x y) :
    G.Complete ∧ G.order = 4 ∧ G.size = 6 ∧ R.faceCount = 4 := by
  have s : G.Complete := ⟨m.1,h⟩
  have t := complete_planar_le ⟨R⟩ s
  have n := t.antisymm m.2.1
  have a := complete_edge_number s
  rw [n] at a
  have b := m.euler
  exact ⟨s,n,by omega,by omega⟩

theorem Polyhedral.corner_or_triangle (m : R.Polyhedral) :
    (∃ U, R.faceDegree U = 3) ∨ ∃ v, G.degree v = 3 := by
  by_contra! h
  have a := R.face_lower_sum (a := 4) (fun U => by have := h.1 U;have := m.face U;omega)
  have b := Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 4) (g := G.degree)
    (fun v _ => by change 4 ≤ G.degree v;have := h.2 v;have := m.vertex v;omega)
  rw [G.handshaking,Finset.sum_const,Finset.card_univ,smul_eq_mul] at b
  have t := m.euler
  unfold order at t
  omega

omit [DecidableEq V] in
theorem odd_face_count (R : G.PlaneGraph) [Fintype R.Face] :
    Even (Finset.univ.filter (fun U => Odd (R.faceDegree U))).card := by
  rw [← Finset.even_sum_iff_even_card_odd,R.face_degree_sum]
  exact even_two_mul _

omit [DecidableEq V] in
theorem odd_faces_even (R : G.PlaneGraph) (h : ∀ U, Odd (R.faceDegree U)) :
    Even R.faceCount := by
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  simpa [h,faceCount,Nat.card_eq_fintype_card] using R.odd_face_count

end Representation
end Xu.UGraph
