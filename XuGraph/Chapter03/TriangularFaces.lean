import XuGraph.Chapter03.FaceVertices

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {e : E} {x y z : V}

theorem triangle_not_bridge (h : G.ends e = s(x,y))
    (n : x ≠ z) (m : y ≠ z) (a : G.Adj x z) (b : G.Adj y z) : ¬G.Bridge e := by
  intro p
  obtain ⟨S,k⟩ := G.bridge_cut p
  have yz : ∀ v, G.Adj v z → (v ∈ S ↔ z ∈ S) := by
    rintro v ⟨i,t⟩
    by_contra r
    have eq : i = e := (show i ∈ ({e} : Set E) by rw [← k];exact (G.sides t).mpr r)
    subst i
    rcases Sym2.eq_iff.mp (h.symm.trans t) with d|d
    · exact m d.2
    exact n d.1
  exact (G.sides (S := S) h).mp (by rw [k];exact rfl) ((yz x a).trans (yz y b).symm)

namespace Representation
variable (R : G.PlaneGraph) [Finite V] [Finite E]

def faceVertices (U : R.Face) := {x | R.touches U x}

theorem cofacial_complete (s : G.MaximalPlanar) (U : R.Face) (a : (R.faceVertices U).Nonempty) :
    (G.restrict (Subgraph.induced G.Inc (R.faceVertices U) a)).Complete :=
  restrict_complete s.1 _ (fun _ h => h)
    (fun _ i _ j n => R.maximal_clique s U i j n)

theorem cofacial_le (s : G.MaximalPlanar) (U : R.Face) :
    (R.faceVertices U).ncard ≤ 3 := by
  by_contra! h
  have a : (R.faceVertices U).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let H := Subgraph.induced G.Inc (R.faceVertices U) a
  letI := Fintype.ofFinite H.verts
  letI := Fintype.ofFinite H.edges
  have c : (G.restrict H).Complete := R.cofacial_complete s U a
  have m : (G.restrict H).order = (R.faceVertices U).ncard := by
    change Fintype.card H.verts = _
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rfl
  have g := complete_planar_le (s.2.1.restrict H) c
  have n : (G.restrict H).order = 4 := by omega
  exact (R.restrict H).cover_four (U := R.largerFace H U) c.1 n
    (fun v => R.touches_restrict H U v v.property) c

theorem cofacial_size (s : G.MaximalPlanar) (U : R.Face) (h : 2 ≤ R.faceCount) :
    (R.faceVertices U).ncard = 3 ∧ (R.boundary U).ncard = 3 := by
  letI := Fintype.ofFinite E
  obtain ⟨C,m,x,p,t,j⟩ := R.boundary_cycle h U
  have size₁ := G.simple_cycle_lower s.1 p t
  have sub : p.edges.toFinset ⊆ C := fun _ l => (j _).mpr (List.mem_toFinset.mp l)
  have size₂ := Finset.card_le_card (sub.trans m)
  rw [List.toFinset_card_of_nodup t.2.2,← Set.ncard_eq_toFinset_card'] at size₂
  have l : 3 ≤ (R.boundary U).ncard := size₁.trans size₂
  obtain ⟨e,b⟩ := Set.nonempty_of_ncard_ne_zero (s := R.boundary U) (by omega)
  have a : (R.faceVertices U).Nonempty := ⟨_,(R.touches_ends b).1⟩
  let H := Subgraph.induced G.Inc (R.faceVertices U) a
  letI := Fintype.ofFinite H.verts
  letI := Fintype.ofFinite H.edges
  have v : R.boundary U ⊆ H.edges := fun _ i _ k => R.touches_of_inc i k
  have hi := Set.ncard_le_ncard v
  have eq := complete_edge_number (G := G.restrict H) (R.cofacial_complete s U a)
  change 2 * Fintype.card H.edges = Fintype.card H.verts * (Fintype.card H.verts - 1) at eq
  simp only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] at eq
  have up : H.verts.ncard ≤ 3 := R.cofacial_le s U
  have z := Nat.mul_le_mul up (Nat.sub_le_sub_right up 1)
  have three : H.verts.ncard = 3 := by
    by_contra ne
    have k := Nat.mul_le_mul (show H.verts.ncard ≤ 2 from by omega)
      (show H.verts.ncard - 1 ≤ 1 from by omega)
    omega
  exact ⟨three,by omega⟩

theorem cofacial_nonbridge (s : G.MaximalPlanar) (U : R.Face) (h : 2 ≤ R.faceCount)
    (b : e ∈ R.boundary U) : ¬G.Bridge e := by
  have size := (R.cofacial_size s U h).1
  have n : ¬R.faceVertices U ⊆ {R.first e,R.last e} := by
    intro sub
    have hi := (Set.ncard_le_ncard sub).trans (Set.ncard_pair (R.end_ne s.1.1 e)).le
    omega
  obtain ⟨v,t,k⟩ := Set.not_subset.mp n
  rw [mem_insert_iff,mem_singleton_iff,not_or] at k
  obtain ⟨p,q⟩ := R.touches_ends b
  exact triangle_not_bridge (R.endpoints _).symm (Ne.symm k.1) (Ne.symm k.2)
    (R.maximal_clique s U p t (Ne.symm k.1)) (R.maximal_clique s U q t (Ne.symm k.2))

end Representation
end
end Xu.UGraph
