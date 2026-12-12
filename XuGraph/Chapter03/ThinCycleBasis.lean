import XuGraph.Chapter03.FacialBasis
import XuGraph.Chapter02.CutDecomposition

namespace Xu
open Finset
open scoped symmDiff
variable {E ι V W : Type*} [DecidableEq E] [Fintype E]
  {B : ι → Finset E} {G : UGraph V E} {H : UGraph W E}

theorem GeneratedBy.erase [DecidableEq ι] {S I : Finset ι} {i : ι} {C : Finset E}
    (l : S ⊆ I) (m : i ∈ S) (k : binarySum B S = ∅) (h : GeneratedBy B I C) :
    GeneratedBy B (I.erase i) C := by
  obtain ⟨T,t,rfl⟩ := h
  by_cases w : i ∈ T
  · refine ⟨T ∆ S,?_,?_⟩
    · intro x y
      rw [mem_symmDiff] at y
      exact mem_erase.mpr ⟨by rintro rfl;tauto,y.elim (fun u => t u.1) (fun u => l u.1)⟩
    rw [binarySum_diff,k];ext;simp [mem_symmDiff]
  exact ⟨T,fun j a => mem_erase.mpr ⟨by rintro rfl;exact w a,t a⟩,rfl⟩

namespace UGraph
variable [DecidableEq V]

def HasThinBasis (G : UGraph V E) :=
  ∃ I : Finset (Finset E), G.BinaryBasis id I ∧ Thin id I

def MacLane (G : UGraph V E) := G.Planar ↔ G.HasThinBasis

theorem thin_of_generators {I : Finset (Finset E)} (c : ∀ C ∈ I, Chain.CycleEdges G.step C)
    (a : Thin id I) (t : ∀ X, G.EvenOn X → GeneratedBy id I X) : G.HasThinBasis := by
  classical
  let F := I.powerset.filter fun J => ∀ X, G.EvenOn X → GeneratedBy id J X
  have u : I ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl _),t⟩
  obtain ⟨J,h,k⟩ := exists_min_image F card ⟨I,u⟩
  obtain ⟨f,b⟩ := mem_filter.mp h
  have m := mem_powerset.mp f
  refine ⟨J,binaryBasis_of_total (fun i l => c i (m l)) b ?_,a.subset m⟩
  intro S l z
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨i,j⟩
  have g : J.erase i ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans m),fun X e => (b X e).erase l j z⟩
  exact (card_lt_card (erase_ssubset (l j))).not_ge (k _ g)

theorem DualOn.thin [Fintype W] (d : G.DualOn H) : G.HasThinBasis := by
  classical
  letI := H.vertices
  choose parts f g using fun v : W => H.cut_partition
    (show H.CutEdges (H.vertexCuts v) from ⟨{v},fun _ => H.mem_cutFin⟩)
  let I := univ.biUnion parts
  have lift (A : Finset E) (a : A ∈ I) : ∃ v, A ∈ parts v := by
    obtain ⟨v,_,m⟩ := mem_biUnion.mp a
    exact ⟨v,m⟩
  choose! index ins using lift
  have unit (v : W) : GeneratedBy id I (H.vertexCuts v) := by
    refine ⟨parts v,fun a m => mem_biUnion.mpr ⟨v,mem_univ _,m⟩,?_⟩
    ext e
    rw [mem_binarySum,occurrences]
    by_cases k : e ∈ H.vertexCuts v
    · obtain ⟨A,⟨m,j⟩,q⟩ := g v e k
      have z : (parts v).filter (fun B => e ∈ id B) = {A} := by
        ext B
        rw [mem_filter,mem_singleton]
        exact ⟨q B,by rintro rfl;exact ⟨m,j⟩⟩
      rw [z,card_singleton]
      exact iff_of_true rfl k
    have z : (parts v).filter (fun B => e ∈ id B) = ∅ := by
      apply filter_eq_empty_iff.mpr
      exact fun B b m => k ((f v B b).2 m)
    rw [z];simp [k]
  apply thin_of_generators (I := I)
  · exact fun A a => (d A).mpr (f _ _ (ins A a)).1
  · intro e
    refine le_trans ?_ (H.thin_cuts univ e)
    refine card_le_card_of_injOn index ?_ ?_
    · intro A a
      obtain ⟨m,l⟩ := mem_filter.mp a
      exact mem_filter.mpr ⟨mem_univ _,(f _ _ (ins A m)).2 l⟩
    intro A a B b p
    obtain ⟨u,x⟩ := mem_filter.mp a
    obtain ⟨v,y⟩ := mem_filter.mp b
    exact (g (index A) e ((f _ _ (ins A u)).2 x)).unique
      ⟨ins A u,x⟩ ⟨p.symm ▸ ins B v,y⟩
  intro X k
  obtain ⟨S,sub,rfl⟩ := H.generate_cuts H.vertices.some ((d.even_cut X).mp k)
  clear k sub
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by rw [binarySum_empty,binarySum_empty]⟩
  | @insert i S l ih =>
    rw [binarySum_insert l]
    exact GeneratedBy.closed (unit i) ih

theorem Planar.thin [Finite V] (p : G.Planar) : G.HasThinBasis := by
  classical
  obtain ⟨R⟩ := p
  letI := Fintype.ofFinite V
  letI := R.faces_finite
  letI := Fintype.ofFinite R.Face
  exact R.cycle_bond.thin

end UGraph
end Xu
