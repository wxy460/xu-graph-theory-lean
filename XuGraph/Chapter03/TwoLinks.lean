import XuGraph.Chapter03.SeparateDrawings
import XuGraph.Chapter03.BoundaryCycles

namespace Xu.UGraph
open Set
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

theorem side_cut (G : UGraph V E) (H : UGraph W F) (x : V) (y : W) (d : Option (E ⊕ F)) :
    d ∈ ((G.sideBySide H).addEdge (.inl x) (.inr y)).cut
      (range (Sum.inl : V → V ⊕ W)) ↔ d = none := by
  cases d with
  | none => exact iff_of_true ⟨_,mem_range_self x,Sum.inr y,by simp,rfl⟩ rfl
  | some e =>
    refine iff_of_false ?_ (by simp)
    rintro ⟨_,⟨a,rfl⟩,b,n,m⟩
    rcases b with b|b
    · exact n (mem_range_self _)
    rcases e with e|e
    · change Sym2.map Sum.inl (G.ends e) = s(Sum.inl a,Sum.inr b) at m
      rw [← G.at_pair,Sym2.map_mk,Sym2.eq_iff] at m
      simp at m
    change Sym2.map Sum.inr (H.ends e) = s(Sum.inl a,Sum.inr b) at m
    rw [← H.at_pair,Sym2.map_mk,Sym2.eq_iff] at m
    simp at m

variable [Finite V] [Finite E] [Finite W] [Finite F]

namespace Representation
variable (R : G.PlaneGraph)

theorem sides_of_cut {e : E} (S : Set V) (q : ∀ i, i ∈ G.cut S ↔ i = e)
    {U T : R.Face} (a : e ∈ R.boundary U) (b : e ∈ R.boundary T) : U = T := by
  classical
  letI := Fintype.ofFinite E
  let f := fun W : R.Face => if R.firstFace e = W then (1 : ℚ) else 0
  have t := (R.potential_zero_iff f e).mp
    (R.cut_not_single (R.facePotential f) (F := Finset.univ) (by simp)
      (Finset.mem_univ e) S (fun i _ => q i))
  have j : R.firstFace e = R.secondFace e := by
    by_contra n
    simp [f,n] at t
  rw [R.sides,j,or_self] at a b
  exact a.trans b.symm

theorem subface_pair {K : Set ℂ} {U : Region K} {W Z : R.Face} {e : E}
    (c : R.carrier ⊆ K ∪ R.openArc e) (p : W.points ⊆ U.points) (q : Z.points ⊆ U.points)
    (n : W ≠ Z) : e ∈ R.boundary W := by
  by_contra h
  have t : closure W.points ∩ U.points ⊆ W.points := by
    rintro z ⟨a,b⟩
    apply W.closure_out R.compact.isClosed a
    intro m
    obtain ⟨v,j,rfl⟩ := (c m).resolve_left (U.outside b)
    exact h ⟨v,j,a,fun t => W.outside (interior_subset t) m⟩
  have d := U.connected.isPreconnected.subset_of_closure_inter_subset
    (W.isOpen R.compact.isClosed) ⟨_,p W.anchor_mem,W.anchor_mem⟩ t
  exact n (W.eq_of_mem Z (d (q Z.anchor_mem)) Z.anchor_mem)

theorem across_cut {e : E} (S : Set V) (q : ∀ i, i ∈ G.cut S ↔ i = e)
    {K : Set ℂ} (k : IsClosed K) (s : K ⊆ R.carrier) (c : R.carrier ⊆ K ∪ R.openArc e)
    {U : Region K} {x y : V} (u : R.point x ∈ closure U.points) (v : R.point y ∈ closure U.points) :
    R.share x y := by
  obtain ⟨W,p,w⟩ := R.child_closure k s U u
  obtain ⟨Z,r,t⟩ := R.child_closure k s U v
  have d : W = Z := by
    by_contra n
    exact n (R.sides_of_cut S q (R.subface_pair c p r n) (R.subface_pair c r p (Ne.symm n)))
  subst Z
  exact ⟨W,w,t⟩

end Representation

def linkedPair (G : UGraph V E) (H : UGraph W F) (x y : V) (a b : W) :=
  ((G.sideBySide H).addEdge (.inl x) (.inr a)).addEdge (.inl y) (.inr b)

theorem linkedPair_planar {x y : V} {a b : W} {R : G.PlaneGraph} {T : H.PlaneGraph}
    (h : R.share x y) (j : T.share a b) : (G.linkedPair H x y a b).Planar := by
  obtain ⟨L,U,i,m,k,l⟩ := R.paired T h j
  obtain ⟨D,t,_,p⟩ := L.prepare_faces
  obtain ⟨W',r⟩ := p U
  obtain ⟨A,d,z,u,v⟩ := t.insert (by simp : Sum.inl x ≠ (Sum.inr a : V ⊕ W)) W' (r _ i) (r _ k)
  obtain ⟨Q,e,f⟩ := A.across_cut _ (G.side_cut H x a) D.compact.isClosed u v (U := W')
    (x := .inl y) (y := .inr b) (by rw [z];exact r _ m) (by rw [z];exact r _ l)
  obtain ⟨B,_⟩ := d.insert (by simp : Sum.inl y ≠ (Sum.inr b : V ⊕ W)) Q e f
  exact ⟨B⟩

end Xu.UGraph
