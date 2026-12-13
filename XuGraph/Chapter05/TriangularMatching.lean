import XuGraph.Chapter03.DualTriangulation
import XuGraph.Chapter04.StrongOrientation
import XuGraph.Chapter05.RegularFactors
import XuGraph.Chapter05.RegularMatching

namespace Xu.UGraph
open Finset
variable {V E : Type*} [Fintype E] {G : UGraph V E} {S : Finset E}

omit [Fintype E] in
theorem CutEdges.bipartite [Nontrivial V] (h : G.CutEdges S) :
    (G.onEdges S).Bipartite := by
  obtain ⟨U,t⟩ := h
  exact bipartite_iff_cut_all.mpr ⟨inferInstance,U,fun e =>
    iff_of_true (mem_univ _) ((t _).mp e.property)⟩

theorem bipartite_cut (h : (G.onEdges S).Bipartite) : ∃ T, S ⊆ T ∧ G.CutEdges T := by
  obtain ⟨_,U,u⟩ := bipartite_iff_cut_all.mp h
  exact ⟨G.cutFin U,fun e m => G.mem_cutFin.mpr ((u ⟨e,m⟩).mp (mem_univ _)),
    U,fun _ => G.mem_cutFin⟩

variable [Fintype V]

theorem Cubic.even_bound [DecidableEq V] (c : G.Cubic) (a : G.EvenOn S) : S.card ≤ G.order := by
  have h (x : V) : G.degreeOn S x ≤ 2 := by
    have u : G.degreeOn S x ≤ G.degree x := sum_le_sum_of_subset (subset_univ _)
    rw [c x] at u
    obtain ⟨i,t⟩ := a x
    omega
  have z := sum_le_sum (s := univ) (fun x _ => h x)
  unfold degreeOn at z
  rw [sum_comm] at z
  simpa [multiplicity_sum,order] using z

theorem MaximalPlanar.two_thirds (g : G.MaximalPlanar) (p : 3 ≤ G.order) :
    ∃ S : Finset E, (G.onEdges S).Bipartite ∧ 3*S.card = 2*G.size ∧
      ∀ T, (G.onEdges T).Bipartite → T.card ≤ S.card := by
  classical
  obtain ⟨R⟩ := g.2.1
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp
    (show 1 < G.order by omega)
  haveI : Nontrivial R.Face := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [← Nat.card_eq_fintype_card];exact R.maximal_faces g p)
  have r := R.dual_cubic g p
  have c : R.dual.KEdgeConnected 2 := by
    apply R.dual.k_edge_iff.mpr
    intro U a b
    obtain ⟨e,m⟩ := R.dual.connected_iff_cut.mp R.dual_connected U a b
    exact le_trans (by decide : 2 ≤ 3) (R.dual_cut_lower g.1 U ⟨e,R.dual.mem_cutFin.mpr m⟩)
  obtain ⟨M,m⟩ := petersen_matching (R.maximal_loopless g p) r c
  have a : R.dual.Factor 1 M.toFinset := (one_factor m.1.1).mpr (by simpa using m)
  have d := a.complement (l := 2) r
  have b := (R.dual_cut_even _).mpr (show R.dual.EvenOn M.toFinsetᶜ from
    fun x => ⟨1,d x⟩)
  have u : (M.toFinsetᶜ).card = R.dual.order := by
    have y := (R.dual.onEdges M.toFinsetᶜ).regular_count (factor_iff.mp d)
    simp only [size,order,Fintype.card_coe] at y
    unfold order
    omega
  refine ⟨_,b.bipartite,?_,?_⟩
  · rw [u,mul_comm]
    exact R.dual.regular_count r
  intro T t
  obtain ⟨U,i,v⟩ := bipartite_cut t
  rw [u]
  exact (card_le_card i).trans (r.even_bound ((R.dual_cut_even U).mp v))

end Xu.UGraph
