import XuGraph.Chapter03.OuterFaceExamples
import XuGraph.Chapter03.OuterBounds
import XuGraph.Chapter03.PlaneDegrees

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E]

theorem Outerplanar.subset_edges (p : G.Outerplanar) (s : G.Simple)
    {S : Set V} (m : S.Nonempty) (k : 2 ≤ S.ncard) :
    {e | G.inside S e}.ncard + 3 ≤ 2 * S.ncard := by
  let H := Subgraph.induced G.Inc S m
  letI := Fintype.ofFinite H.verts
  letI := Fintype.ofFinite H.edges
  have v : (G.restrict H).order = S.ncard := by
    change Fintype.card H.verts = S.ncard
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rfl
  have d : (G.restrict H).size = {e | G.inside S e}.ncard := by
    change Fintype.card H.edges = _
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    rfl
  rw [← v] at k ⊢
  rw [← d]
  exact (p.restrict H).edges (restrict_simple s H) k

theorem MaximalOuterplanar.robust (p : G.MaximalOuterplanar) (n : 3 ≤ G.order) :
    G.Robust univ := by
  by_contra r
  obtain ⟨A,B,a,b,l,t,u,m,q⟩ := (em (G.Joined univ)).elim
    (fun h => separate_at_cut h ⟨G.vertices.some,trivial⟩ r) (fun h => separate_pieces h)
  have lower (S T : Set V) (j : T ⊂ univ)
      (d : ∀ e, G.inside S e ∨ G.inside T e) : 2 ≤ S.ncard := by
    obtain ⟨x,_,w⟩ := Set.not_subset.mp j.2
    have h : {v | G.Adj x v} ⊆ S := by
      rintro y ⟨e,k⟩
      exact ((d e).resolve_right (fun i => w (i _ (by simp [Inc,k])))) _ (by simp [Inc,k])
    exact (p.degree_two n x).trans ((neighbor_count p.1 x).symm.trans_le (ncard_le_ncard h))
  have f (e : E) := q e (fun _ _ => trivial)
  have sa := p.2.1.subset_edges p.1 a (lower A B t f)
  have sb := p.2.1.subset_edges p.1 b (lower B A l fun e => (f e).symm)
  have c : G.size ≤ {e | G.inside A e}.ncard + {e | G.inside B e}.ncard := by
    have z := ncard_union_le {e | G.inside A e} {e | G.inside B e}
    rw [eq_univ_of_forall (fun e => show e ∈ {e | G.inside A e} ∪ {e | G.inside B e} from f e),
      ncard_univ,Nat.card_eq_fintype_card] at z
    exact z
  have d := ncard_union_add_ncard_inter A B
  rw [u,ncard_univ,Nat.card_eq_fintype_card] at d
  have i := ncard_le_one_iff_subsingleton.mpr m
  have z := p.edges (by omega)
  change G.order + _ = _ at d
  omega

theorem MaximalOuterplanar.hamiltonian (p : G.MaximalOuterplanar) (n : 3 ≤ G.order) :
    G.Hamiltonian :=
  (p.2.1.hamilton_iff n).mpr (p.robust n).block

theorem MaximalOuterplanar.inner_faces (p : G.MaximalOuterplanar) (n : 3 ≤ G.order)
    (R : G.PlaneGraph) : Nat.card R.BoundedFace = G.order - 2 := by
  have a := R.euler (p.robust n).block.1
  have b := R.count_inner
  have c := p.edges (by omega)
  omega

variable [DecidableEq V]
open Finset in
theorem MaximalOuterplanar.three_small (p : G.MaximalOuterplanar) (n : 3 ≤ G.order) :
    3 ≤ (univ.filter (fun v => G.degree v ≤ 3)).card := by
  have a : ∑ _ : V, (4 : ℕ) ≤ ∑ v : V, (G.degree v + 2 * if G.degree v ≤ 3 then 1 else 0) := by
    apply sum_le_sum
    intro v _
    have b := p.degree_two n v
    split <;> omega
  rw [sum_const,smul_eq_mul,card_univ,sum_add_distrib,G.handshaking,← Finset.mul_sum,
    sum_boole,Nat.cast_id] at a
  have e := p.edges (by omega)
  unfold order at e
  omega

theorem MaximalOuterplanar.two_ears (p : G.MaximalOuterplanar) (n : 3 ≤ G.order) :
    ∃ a b, a ≠ b ∧ G.degree a = 2 ∧ G.degree b = 2 := by
  by_cases r : 4 ≤ G.order
  · obtain ⟨a,b,k,_,u,v⟩ := p.2.1.two_nonadjacent p.1 r
    exact ⟨a,b,k,le_antisymm u (p.degree_two n a),le_antisymm v (p.degree_two n b)⟩
  have d (x : V) : G.degree x = 2 := by
    have a := p.degree_two n x
    have b : G.degree x < G.order := by
      rw [G.simple_degree p.1]
      exact (G.toSimpleGraph p.1).degree_lt_card_verts _
    omega
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < G.order by omega)
  obtain ⟨a,b,h⟩ := exists_pair_ne V
  exact ⟨a,b,h,d a,d b⟩

omit [Fintype E] [DecidableEq V] in
theorem drop_order (G : UGraph V E) (x : V) (m : ∃ v, v ≠ x)
    [Fintype (G.offVertex x m).verts] :
    (G.dropVertex x m).order + 1 = G.order := by
  change Fintype.card (G.offVertex x m).verts + 1 = Fintype.card V
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have u : (G.offVertex x m).verts = univ \ {x} := by ext; simp [offVertex,Subgraph.induced]
  rw [u,ncard_diff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_eq_fintype_card]
  letI := G.vertices
  exact Nat.sub_add_cancel Fintype.card_pos

theorem drop_size (s : G.Simple) (x : V) (m : ∃ v, v ≠ x)
    [Fintype (G.offVertex x m).edges] :
    (G.dropVertex x m).size + G.degree x = G.size := by
  have u : (G.offVertex x m).edges = ↑(G.internalEdges (Finset.univ.erase x)) := by
    ext e
    simp [offVertex,Subgraph.induced,internalEdges]
  change Fintype.card (G.offVertex x m).edges + G.degree x = G.size
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,u,ncard_coe_finset]
  exact erase_internal s x

theorem MaximalOuterplanar.erase_ear (p : G.MaximalOuterplanar) (n : 3 ≤ G.order)
    {x : V} (d : G.degree x = 2) (m : ∃ v, v ≠ x) : (G.dropVertex x m).MaximalOuterplanar := by
  letI := Fintype.ofFinite (G.offVertex x m).verts
  letI := Fintype.ofFinite (G.offVertex x m).edges
  have v := G.drop_order x m
  have e := drop_size p.1 x m
  have f := p.edges (by omega)
  exact (outer_maximal_iff (G := G.dropVertex x m) (restrict_simple p.1 _) (p.2.1.restrict _) (by omega)).mpr (by omega)

end Xu.UGraph
