import XuGraph.Chapter03.SubdivisionDual
import XuGraph.Chapter02.ForestComponents
import XuGraph.Chapter03.HalfBridges

namespace Xu.UGraph
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (G : UGraph V E)

def slice [Fintype E] (x : V) (C : Finset E) : Finset (G.component x).edges :=
  univ.filter fun i => i.val ∈ C

theorem mem_slice [Fintype E] (x : V) (C : Finset E) (e : (G.component x).edges) :
    e ∈ G.slice x C ↔ e.val ∈ C := by simp [slice]

theorem slice_degree [Fintype E] [DecidableEq V] (x : V) (C : Finset E)
    (y : (G.component x).verts) :
    (G.restrict (G.component x)).degreeOn (G.slice x C) y = G.degreeOn C y.val := by
  let H := G.component x
  let j : H.edges ↪ E := Function.Embedding.subtype _
  have k : (G.slice x C).map j ⊆ C := by
    intro i m
    obtain ⟨e,u,rfl⟩ := mem_map.mp m
    exact (G.mem_slice x C e).mp u
  unfold degreeOn
  rw [← sum_subset k, sum_map]
  · apply sum_congr rfl
    intro i _
    change _ = multiplicity _ (G.ends i.val)
    rw [← G.restrict_ends H i,← (G.restrict H).at_pair,Sym2.map_mk]
    simp [multiplicity,Subtype.ext_iff]
  intro i v n
  have q : ¬G.Inc i y.val := by
    intro h
    obtain ⟨z,a⟩ := Inc.other_end h
    let f : H.edges := ⟨i,G.component_edge a y.property⟩
    exact n (mem_map.mpr ⟨f,(G.mem_slice _ C f).mpr v,rfl⟩)
  rw [Inc,← G.at_pair,Sym2.mem_iff,not_or] at q
  rw [← G.at_pair]
  simp [multiplicity,Ne.symm q.1,Ne.symm q.2]

def edgePiece (e : E) := Quotient.mk G.related (G.startAt e)

theorem part_edge (q : Quotient G.related) (e : E) :
    e ∈ (G.component q.out).edges ↔ G.edgePiece e = q := by
  constructor
  · intro h
    have m : G.related.r q.out (G.startAt e) := h _ (G.half_mem e false)
    exact (Quotient.sound (G.related.symm m)).trans q.out_eq
  intro h
  exact G.component_edge (G.at_pair e).symm (Quotient.exact (q.out_eq.trans h.symm))

variable {G} {n : Quotient G.related → ℕ}
  (H : ∀ q : Quotient G.related, UGraph (Fin (n q)) (G.component q.out).edges)

def piecesDual : UGraph (Σ q, Fin (n q)) E where
  vertices := (H (Quotient.mk G.related G.vertices.some)).vertices.map (Sigma.mk _)
  ends e := ((H (G.edgePiece e)).ends ⟨e,(G.part_edge _ _).mpr rfl⟩).map (Sigma.mk _)

theorem piecesDual_end (q : Quotient G.related) (e : (G.component q.out).edges) :
    (piecesDual H).ends e.val = ((H q).ends e).map (Sigma.mk q) := by
  have a := (G.part_edge _ _).mp e.property
  generalize he : e.val = d
  obtain ⟨i,k⟩ := e
  change i = d at he
  subst d
  change G.edgePiece i = q at a
  subst q
  rfl

theorem piecesDual_cut (q : Quotient G.related) (e : (G.component q.out).edges)
    (S : Set (Σ q, Fin (n q))) :
    e.val ∈ (piecesDual H).cut S ↔ e ∈ (H q).cut ((fun i => (⟨q,i⟩ : Σ p, Fin (n p))) ⁻¹' S) := by
  have h := piecesDual_end H q e
  rw [← (H q).at_pair,Sym2.map_mk] at h
  rw [(piecesDual H).sides h,(H q).sides ((H q).at_pair e).symm]
  rfl

theorem parts_dual [Fintype E] (d : ∀ q, (G.restrict (G.component q.out)).DualOn (H q)) :
    G.DualOn (piecesDual H) := by
  apply dual_of_even
  intro C
  constructor
  · intro h
    have u (q : Quotient G.related) : (H q).CutEdges (G.slice q.out C) :=
      ((d q).even_cut _).mp fun y => by rw [G.slice_degree];exact h _
    choose S b using u
    let A : Set (Σ q, Fin (n q)) := {x | x.2 ∈ S x.1}
    refine ⟨A,fun e => ?_⟩
    let i : (G.component (G.edgePiece e).out).edges := ⟨e,(G.part_edge _ _).mpr rfl⟩
    exact ((G.mem_slice _ _ i).symm.trans (b _ i)).trans (piecesDual_cut H _ i A).symm
  rintro ⟨S,h⟩ x
  let q := Quotient.mk G.related x
  have a : (H q).CutEdges (G.slice q.out C) :=
    ⟨(fun i => (⟨q,i⟩ : Σ p, Fin (n p))) ⁻¹' S,fun e => (G.mem_slice _ _ _).trans ((h _).trans (piecesDual_cut H q e S))⟩
  let i : (G.component q.out).verts := ⟨x,Quotient.exact q.out_eq⟩
  have b := ((d q).even_cut _).mpr a i
  rw [G.slice_degree] at b
  exact b

theorem dual_components (G : UGraph V E) [Finite V] [Finite E] :
    G.HasDual ↔ ∀ x, (G.restrict (G.component x)).HasDual := by
  letI := Fintype.ofFinite E
  refine ⟨fun d x => (MinorOf.restrict _ _).has_dual d,fun h => ?_⟩
  choose N K a using (fun q : Quotient G.related => h q.out)
  exact (parts_dual K a).has_dual

end
end Xu.UGraph
