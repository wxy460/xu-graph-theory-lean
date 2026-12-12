import XuGraph.Chapter03.FoldDrawing
import XuGraph.Chapter03.PullDrawing
import XuGraph.Chapter01.WhitneyStars

namespace Xu.UGraph
open Set
universe u v
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

theorem Isomorphic.embeds_iff (h : G.Isomorphic H) (X : Type*) [TopologicalSpace X] :
    G.Embeds X ↔ H.Embeds X := by
  constructor
  · rintro ⟨R⟩
    obtain ⟨p⟩ := h.symm
    have a : H.Preserves G p.vertex.toEmbedding p.edge.toEmbedding :=
      fun e => (p.map_ends e).symm
    exact ⟨R.pull a⟩
  rintro ⟨R⟩
  obtain ⟨p⟩ := h
  have a : G.Preserves H p.vertex.toEmbedding p.edge.toEmbedding :=
    fun e => (p.map_ends e).symm
  exact ⟨R.pull a⟩

theorem subdivide_simple (s : G.Simple) (S : Set E) : (G.subdivide S).Simple := by
  refine ⟨G.divided_loopless S (fun e k => (s.1 e k).elim),?_⟩
  have ne (e : E) : G.startAt e ≠ G.finishAt e := by
    intro h
    apply s.1 e
    rwa [Loop,← G.at_pair,Sym2.mk_isDiag_iff]
  rintro (x|⟨x,i⟩) (y|⟨y,j⟩) h
  · apply congrArg Sum.inl
    apply Subtype.ext
    apply s.2
    have k := congrArg (Sym2.map (Sum.elim id (fun e : ↥S => G.startAt e.val))) h
    change s(G.startAt x.val,G.finishAt x.val) = s(G.startAt y.val,G.finishAt y.val) at k
    rwa [G.at_pair,G.at_pair] at k
  · cases j <;> simp [subdivide,partStart,partFinish] at h
  · cases i <;> simp [subdivide,partStart,partFinish] at h
  cases i <;> cases j <;> simp [subdivide,partStart,partFinish] at h
  · rw [h.2]
  · obtain ⟨k,rfl⟩ := h;exact (ne _ k).elim
  · obtain ⟨rfl,k⟩ := h;exact (ne _ k.symm).elim
  rw [h.1]

inductive Subdivision {V E : Type u} (G : UGraph V E) :
    {W F : Type u} → UGraph W F → Prop
  | refl : Subdivision G G
  | split {W F : Type u} {H : UGraph W F} (h : Subdivision G H)
      (S : Set F) (n : S.Finite) : Subdivision G (H.subdivide S)
  | iso {W F A B : Type u} {H : UGraph W F} {K : UGraph A B} (h : Subdivision G H)
      (p : H.Isomorphic K) : Subdivision G K

def ContainsSubdivision (G : UGraph V E) {W F : Type u} (H : UGraph W F) :=
  ∃ (A B : Type u) (K : UGraph A B), H.Subdivision K ∧
    ∃ (φ : A ↪ V) (j : B ↪ E), K.Preserves G φ j

section
variable {A B C D : Type u} {K : UGraph A B} {L : UGraph C D}

theorem splitEdge_subdivision (K : UGraph A B) (e : B) : K.Subdivision (K.splitEdge e) :=
  .split .refl _ (finite_singleton _)

theorem Subdivision.embeds_iff (p : K.Subdivision L) (X : Type*) [TopologicalSpace X] :
    L.Embeds X ↔ K.Embeds X := by
  induction p with
  | refl => rfl
  | @split _ _ M _ S _ ih => exact (M.embeds_subdivision_iff S).trans ih
  | iso _ a ih => exact (a.embeds_iff X).symm.trans ih

theorem Subdivision.planar_iff (p : K.Subdivision L) : L.Planar ↔ K.Planar :=
  p.embeds_iff ℂ

theorem Subdivision.nonplanar (p : K.Subdivision L) (h : K.Nonplanar) :
    L.Nonplanar := fun q => h (p.planar_iff.mp q)

theorem ContainsSubdivision.of_adj (p : K.Subdivision L) (s : L.Simple)
    (φ : C ↪ V) (a : ∀ x y, L.Adj x y → G.Adj (φ x) (φ y)) :
    G.ContainsSubdivision K :=
  ⟨C,D,L,p,φ,preserves_of_adj s φ a⟩

theorem ContainsSubdivision.embeds (h : G.ContainsSubdivision K)
    {X : Type*} [TopologicalSpace X] (p : G.Embeds X) : K.Embeds X := by
  obtain ⟨_,_,_,q,_,_,u⟩ := h
  exact (q.embeds_iff X).mp ⟨p.some.pull u⟩

theorem ContainsSubdivision.nonplanar (h : G.ContainsSubdivision K) (n : K.Nonplanar) :
    G.Nonplanar := fun p => n (h.embeds p)

end
end Xu.UGraph
