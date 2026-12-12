import XuGraph.Chapter03.ExtendWires
import XuGraph.Chapter03.DualSpaces

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {e : E}

theorem even_single [DecidableEq V] : G.EvenOn {e} ↔ G.Loop e := by
  rw [Loop,← G.at_pair,Sym2.mk_isDiag_iff]
  constructor
  · intro h
    by_contra k
    have m := h (G.startAt e)
    simp [degreeOn,← G.at_pair,multiplicity,Ne.symm k] at m
  intro k x
  simp [degreeOn,← G.at_pair,k,multiplicity,Even]
  exact ⟨_,rfl⟩

namespace Representation
variable [Finite V] [Finite E] (R : G.PlaneGraph)

include R in
theorem bridge_single : G.Bridge e ↔ G.CutEdges {e} := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  rw [R.dual_cut_even,even_single,R.dual_loop]

end Representation

abbrev HalfVertices (V E : Type*) := V ⊕ ↥(univ : Set E)

abbrev half (e : E) (b : Bool) : Pieces (univ : Set E) := .inr (⟨e,trivial⟩,b)
abbrev mark (V : Type*) (e : E) : HalfVertices V E := .inr ⟨e,trivial⟩
def endAt (G : UGraph V E) (e : E) : Bool → V
  | false => G.startAt e
  | true => G.finishAt e

theorem half_ends (G : UGraph V E) (e : E) (b : Bool) :
    (G.subdivide univ).ends (half e b) = s(.inl (G.endAt e b),mark V e) := by
  cases b
  · rfl
  exact Sym2.eq_swap

theorem half_mem (G : UGraph V E) (e : E) (b : Bool) : G.Inc e (G.endAt e b) := by
  rw [Inc,← G.at_pair]
  cases b <;> simp [endAt]

theorem half_cut (a : G.Bridge e) (b : Bool) :
    (G.subdivide univ).CutEdges {half e b} := by
  obtain ⟨S,h⟩ := G.bridge_cut a
  let A : Set (HalfVertices V E) := {z | Sum.elim id (fun i => G.endAt i.val (!b)) z ∈ S}
  refine ⟨A,?_⟩
  rintro (i|⟨⟨d,_⟩,l⟩)
  · exact (i.property trivial).elim
  change half d l ∈ ({half e b} : Finset _) ↔ half d l ∈ (G.subdivide univ).cut A
  rw [(G.subdivide univ).sides (G.half_ends d l)]
  change _ ↔ ¬(G.endAt d l ∈ S ↔ G.endAt d (!b) ∈ S)
  have t : d = e ↔ ¬(G.startAt d ∈ S ↔ G.finishAt d ∈ S) := by
    rw [← G.sides (G.at_pair d).symm,h,mem_singleton_iff]
  cases b <;> cases l <;> simp [half,endAt,Subtype.ext_iff] <;> tauto

theorem half_of_inc {d : Pieces (univ : Set E)} (h : (G.subdivide univ).Inc d (mark V e)) :
    ∃ b, d = half e b := by
  rcases d with i|⟨⟨i,_⟩,b⟩
  · exact (i.property trivial).elim
  change (G.subdivide univ).Inc (half i b) _ at h
  rw [Inc,G.half_ends] at h
  simp [mark,Subtype.ext_iff] at h
  subst i
  exact ⟨b,rfl⟩

end
end Xu.UGraph
