import XuGraph.Chapter03.ThinCycleBasis

namespace Xu.UGraph
open Finset
variable {V W Y E F : Type*} {G : UGraph V E} {H : UGraph W F} {K : UGraph W E}

def CombinatorialDual (G : UGraph V E) (H : UGraph W F) :=
  ∃ φ : E ≃ F, ∀ C, Chain.CycleEdges G.step C ↔ H.Bond (C.map φ.toEmbedding)

def HasDual (G : UGraph V E) := ∃ n : ℕ, ∃ L : UGraph (Fin n) E, G.DualOn L

def Whitney (G : UGraph V E) := G.Planar ↔ G.HasDual

def labelEdges (H : UGraph W F) (φ : E ≃ F) : UGraph W E :=
  ⟨H.vertices,H.ends ∘ φ⟩

def labelVertices (K : UGraph W E) (f : W ≃ Y) : UGraph Y E :=
  ⟨K.vertices.map f,fun e => (K.ends e).map f⟩

theorem label_cut (H : UGraph W F) (φ : E ≃ F) (C : Finset E) :
    (H.labelEdges φ).IsCut C ↔ H.IsCut (C.map φ.toEmbedding) := by
  rw [IsCut,IsCut,map_nonempty]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨S,h⟩
    refine ⟨S,fun e => ?_⟩
    rw [mem_map_equiv,h]
    change φ (φ.symm e) ∈ H.cut S ↔ _
    rw [φ.apply_symm_apply]
  rintro ⟨S,h⟩
  refine ⟨S,fun e => ?_⟩
  simpa only [mem_map_equiv,φ.symm_apply_apply] using h (φ e)

theorem label_bond (H : UGraph W F) (φ : E ≃ F) (C : Finset E) :
    (H.labelEdges φ).Bond C ↔ H.Bond (C.map φ.toEmbedding) := by
  constructor
  · rintro ⟨h,m⟩
    refine ⟨(H.label_cut φ C).mp h,fun S s t => ?_⟩
    have a : (S.map φ.symm.toEmbedding).map φ.toEmbedding = S := by
      ext e
      simp only [mem_map_equiv,Equiv.symm_symm,φ.apply_symm_apply]
    exact a.symm.trans (congrArg (Finset.map φ.toEmbedding)
      (m _ (map_subset_map (f := φ.toEmbedding) |>.mp (a.symm ▸ s))
        ((H.label_cut φ _).mpr (a.symm ▸ t))))
  rintro ⟨h,m⟩
  exact ⟨(H.label_cut φ C).mpr h,fun S s t => map_injective φ.toEmbedding
    (m _ (map_subset_map.mpr s) ((H.label_cut φ _).mp t))⟩

theorem vertex_label_cut (K : UGraph W E) (f : W ≃ Y) (e : E) (S : Set Y) :
    e ∈ (K.labelVertices f).cut S ↔ e ∈ K.cut (f ⁻¹' S) := by
  have m : (K.labelVertices f).ends e = s(f (K.startAt e),f (K.finishAt e)) := by
    change (K.ends e).map f = _
    rw [← K.at_pair]
    rfl
  rw [(K.labelVertices f).sides m,K.sides (K.at_pair e).symm]
  rfl

theorem vertex_label_bond (K : UGraph W E) (f : W ≃ Y) (C : Finset E) :
    (K.labelVertices f).Bond C ↔ K.Bond C := by
  have j (B : Finset E) : (K.labelVertices f).CutEdges B ↔ K.CutEdges B := by
    constructor
    · rintro ⟨S,h⟩
      exact ⟨f ⁻¹' S,fun e => (h e).trans (K.vertex_label_cut f e S)⟩
    rintro ⟨S,h⟩
    exact ⟨f '' S,fun e => by rw [K.vertex_label_cut,Set.preimage_image_eq _ f.injective,h]⟩
  simp only [Bond,IsCut,j]

theorem DualOn.combinatorial (h : G.DualOn K) : G.CombinatorialDual K := by
  refine ⟨Equiv.refl _,fun C => ?_⟩
  simpa using h C

theorem DualOn.has_dual [Finite W] (h : G.DualOn K) : G.HasDual := by
  letI := Fintype.ofFinite W
  let f := Fintype.equivFin W
  exact ⟨_,K.labelVertices f,fun C => (h C).trans (K.vertex_label_bond f C).symm⟩

theorem CombinatorialDual.label (h : G.CombinatorialDual H) :
    ∃ φ : E ≃ F, G.DualOn (H.labelEdges φ) := by
  obtain ⟨φ,t⟩ := h
  exact ⟨φ,fun C => (t C).trans (H.label_bond φ C).symm⟩

theorem CombinatorialDual.exists_dual [Finite W] (h : G.CombinatorialDual H) : G.HasDual :=
  h.label.choose_spec.has_dual

theorem has_dual_iff (G : UGraph V E) : G.HasDual ↔
    ∃ n : ℕ, ∃ L : UGraph (Fin n) E, G.CombinatorialDual L := by
  constructor
  · rintro ⟨n,L,s⟩
    exact ⟨n,L,s.combinatorial⟩
  rintro ⟨_,_,k⟩
  exact k.exists_dual

theorem Representation.combinatorial (R : G.PlaneGraph) [Fintype V] [Fintype E] :
    G.CombinatorialDual R.dual ∧ R.dual.CombinatorialDual G := by
  letI := R.faces_finite
  exact ⟨R.cycle_bond.combinatorial,R.cycle_bond.symm.combinatorial⟩

theorem Planar.has_dual [Finite V] [Finite E] (h : G.Planar) : G.HasDual := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  obtain ⟨R⟩ := h
  letI := R.faces_finite
  exact R.cycle_bond.has_dual

end Xu.UGraph
