import XuGraph.Chapter03.PrismBasis

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {σ : Equiv.Perm V} [Fintype V] [Fintype E]
  {C : Finset E}

def DihedralOnRim (G : UGraph V E) (σ : Equiv.Perm V) :=
  ∃ C, G.simpleCore.HamiltonEdges C ∧ G.simpleCore.RimSymmetry C σ

namespace Prism

omit [Fintype E] in
theorem bridge_free (s : G.Simple) (n : 3 ≤ G.order) (j : G.Robust Set.univ) (e : E) :
    ¬G.Bridge e := by
  obtain ⟨T,c,i⟩ := j.incident_cycle s n e
  intro a
  obtain ⟨S,h⟩ := G.bridge_cut a
  have p := cycle_cut_parity (T := {e}) c S (by intro x;rw [h];simp)
  simp [i] at p

theorem sufficient (s : G.Simple) (n : 3 ≤ G.order) (j : G.Robust Set.univ)
    (p : G.Outerplanar) (c : G.HamiltonEdges C) (m : G.RimSymmetry C σ) :
    (G.permutationGraph σ).Planar := by
  obtain ⟨R,U,q,u⟩ := p
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  have d := bridge_free s n j
  have h : ∀ F, Chain.CycleEdges G.step (R.dual.vertexCuts F) := by
    intro F
    rw [R.face_row d]
    exact R.rim_cycle s j n F
  apply planar_of_basis s j.2.1 c m (R.face_basis h).1
  intro e
  have l := R.dual.cuts_twice (fun i => mt (R.dual_loop i).mp (d i)) e
  rw [occurrences,card_filter,← sum_erase_add _ _ (mem_univ R.exterior)] at l
  have a : R.dual.vertexCuts R.exterior = C := by
    rw [R.face_row d,R.exterior_unique.unique R.exterior_spec q]
    exact Outerplanar.hamilton_unique ⟨R,U,q,u⟩ s (R.enclosing_cycle s n j U u) c
  rw [a] at l
  rw [occurrences,card_filter]
  exact l

theorem planar_simple (s : G.Simple) (n : 3 ≤ G.order) (j : G.Robust Set.univ)
    (σ : Equiv.Perm V) : (G.permutationGraph σ).Planar ↔
      G.Outerplanar ∧ ∃ C, G.HamiltonEdges C ∧ G.RimSymmetry C σ := by
  constructor
  · intro p
    have a := outer s j.2.1 p
    obtain ⟨C,h⟩ := hamilton_edges_iff.mp (a.hamilton_simple s n j)
    exact ⟨a,C,h,necessary s j.2.1 h p⟩
  rintro ⟨a,C,h,m⟩
  exact sufficient s n j a h m

end Prism

theorem permutation_planar (n : 3 ≤ G.order) (j : G.Block) (σ : Equiv.Perm V) :
    (G.permutationGraph σ).Planar ↔ G.Outerplanar ∧ G.DihedralOnRim σ := by
  letI := Fintype.ofFinite {u : Sym2 V // u ∈ Set.range G.ends ∧ ¬u.IsDiag}
  have h : G.simpleCore.Robust Set.univ := j.robust.mono_adj
    (fun _ _ d t => (G.simpleCore_adj _ _).mpr ⟨t,d⟩)
  have r := Prism.planar_simple G.simpleCore_simple n h σ
  constructor
  · intro p
    obtain ⟨k,m⟩ := r.mp (Prism.mono p fun _ _ _ a => ((G.simpleCore_adj _ _).mp a).1)
    exact ⟨k.of_adj (Function.Embedding.refl _) (fun _ _ d a =>
      (G.simpleCore_adj _ _).mpr ⟨a,d⟩),m⟩
  rintro ⟨k,m⟩
  exact Prism.mono (r.mpr ⟨k.minor G.simpleCore_minor G.simpleCore_simple,m⟩)
    fun _ _ d a => (G.simpleCore_adj _ _).mpr ⟨a,d⟩

end Xu.UGraph
