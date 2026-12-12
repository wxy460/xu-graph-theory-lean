import XuGraph.Chapter03.FaceSeparation

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E}

namespace Representation
variable (R : G.PlaneGraph) [Fintype V] [Fintype E]

theorem face_at [Nontrivial V] (c : G.Connected) (x : V) : ∃ U, R.touches U x := by
  obtain ⟨y,n⟩ := exists_ne x
  obtain ⟨e,z,m,v,_,k⟩ := G.connected_iff_cut.mp c {x} (Set.singleton_nonempty _) ⟨y,n⟩
  obtain rfl : z = x := m
  obtain ⟨U,b⟩ := R.incident_exists e
  exact ⟨U,R.touches_of_inc b (by rw [Inc,k];simp)⟩

theorem maximal_faces (s : G.MaximalPlanar) (n : 3 ≤ G.order) : 2 ≤ R.faceCount := by
  by_contra! h
  have c := R.maximal_connected s
  have a := R.faces_positive
  have one : R.faceCount = 1 := by omega
  have ss := (Nat.card_eq_one_iff_unique.mp one).1
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < G.order from by omega)
  have t (v : V) : R.touches R.exterior v := by
    obtain ⟨U,m⟩ := R.face_at c v
    exact ss.elim U R.exterior ▸ m
  have k : G.Complete := ⟨s.1,fun x y ne => R.maximal_clique s _ (t x) (t y) ne⟩
  have b := R.euler c
  have q := complete_edge_number k
  have m : G.order - 1 = G.size := by omega
  rw [m] at q
  exact (show 2 * G.size < G.order * G.size from
    Nat.mul_lt_mul_of_pos_right (by omega) (by omega)).ne q

theorem boundary_no_bridge (U : R.Face) (h : ∀ e ∈ R.boundary U, ¬G.Bridge e) :
    R.faceDegree U = (R.boundary U).ncard := by
  rw [R.degree_count,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,
    Fintype.card_subtype,card_filter]
  apply sum_congr rfl
  intro e _
  have p := R.incidence_pos U e
  have q : R.incidence U e ≠ 2 := fun k => h e (p.mp (by omega)) ((R.incidence_two U e).mp k).2
  have a : R.incidence U e ≤ 2 := by unfold incidence;split_ifs <;> decide
  split
  · next i => have := p.mpr i;omega
  next i => exact Nat.eq_zero_of_not_pos (mt p.mp i)

theorem maximal_triangles (s : G.MaximalPlanar) (n : 3 ≤ G.order) (U : R.Face) :
    (R.faceVertices U).ncard = 3 ∧ (R.boundary U).ncard = 3 ∧ R.faceDegree U = 3 := by
  have h := R.maximal_faces s n
  obtain ⟨a,b⟩ := R.cofacial_size s U h
  exact ⟨a,b,(R.boundary_no_bridge U (fun _ => R.cofacial_nonbridge s U h)).trans b⟩

end Representation

variable [Fintype V] [Fintype E]

theorem MaximalPlanar.edges (s : G.MaximalPlanar) (n : 3 ≤ G.order) :
    G.size + 6 = 3 * G.order := by
  obtain ⟨R⟩ := s.2.1
  exact (R.all_three_iff s.1 n).mp ⟨R.maximal_connected s,fun U => (R.maximal_triangles s n U).2.2⟩

theorem maximal_planar_iff (s : G.Simple) (p : G.Planar) (n : 3 ≤ G.order) :
    G.MaximalPlanar ↔ G.size + 6 = 3 * G.order :=
  ⟨fun h => h.edges n,maximal_of_size s p n⟩

theorem triangulation_iff (R : G.PlaneGraph) (s : G.Simple) (n : 3 ≤ G.order) :
    Triangulation R ↔ G.Connected ∧ ∀ U, R.faceDegree U = 3 :=
  (maximal_planar_iff s ⟨R⟩ n).trans (R.all_three_iff s n).symm

end
end Xu.UGraph
