import XuGraph.Chapter03.HalfBridges

namespace Xu.UGraph.Representation
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)
    (T : (G.subdivide univ).PlaneGraph)

abbrev corners := {i : T.Face × V // T.touches i.1 (.inl i.2)}

def frame := T.centers.withWires (fun i : T.corners => Sum.inr i.val.1)
  (fun i => Sum.inl (.inl i.val.2))

structure IsFrame (Q : T.frame.PlaneGraph) : Prop where
  access : Q.Accessible
  points : Q.point = T.pins
  sub : T.carrier ⊆ Q.carrier
  spokes : Q.Spokes Sum.inr
  arcs : ∀ i, Q.openArc (.inl i) = T.openArc i

variable [Finite V] [Finite E]

theorem make_frame (a : T.Accessible) : ∃ Q : T.frame.PlaneGraph, T.IsFrame Q := by
  letI := T.faces_finite
  letI := Fintype.ofFinite T.corners
  have s : T.carrier ⊆ T.pinned.carrier := by rw [T.pinned_set];exact subset_union_left
  have b : T.pinned.Spokes Sum.inr := by
    intro U z m j
    rw [T.pinned_set] at m
    obtain ⟨W,rfl⟩ := m.resolve_left (U.outside j)
    exact .inl (congrArg Region.anchor (W.eq_of_mem U W.anchor_mem j))
  obtain ⟨Q,k,l,d,r,w⟩ := extend_wires (T.pins_accessible a) T.compact.isClosed s
    Sum.inr (fun i : T.corners => i.val.1) (fun i => Sum.inl (.inl i.val.2))
    (fun _ => Sum.inr_ne_inl) b (fun W => subset_closure W.anchor_mem) (fun i => i.property)
  exact ⟨Q,k,l,s.trans d,r,w⟩

theorem ready_frame :
    ∃ (A : (G.subdivide univ).PlaneGraph) (σ : R.Face ≃ A.Face), A.Accessible ∧
      (∀ U x, R.touches U x → A.touches (σ U) (.inl x)) ∧
      ∀ U e, e ∈ R.boundary U → A.touches (σ U) (mark V e) := by
  classical
  obtain ⟨A,b,_,f,h⟩ := (R.divided univ).prepare_distinct
    (G.divided_loopless _ (fun _ _ => trivial))
  letI := R.faces_finite
  letI := A.faces_finite
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite E
  letI := Fintype.ofFinite R.Face
  letI := Fintype.ofFinite A.Face
  have d : (R.divided univ).faceCount = R.faceCount := by
    unfold faceCount Face
    rw [R.divided_all]
  have e : (R.divided univ).faceCount = A.faceCount :=
    Nat.add_left_cancel ((R.divided univ).euler_components.trans A.euler_components.symm)
  let g := R.splitFaces.trans f
  have i : Function.Bijective g := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨g.injective,by rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card];exact d.symm.trans e⟩
  refine ⟨A,Equiv.ofBijective g i,b,fun U x m => h _ _ ?_,fun U e l => h _ _ (R.split_touches l)⟩
  exact closure_mono (U.subset_parent (R.divided_sub univ)) m

variable {T} {Q : T.frame.PlaneGraph}

theorem IsFrame.center (w : T.IsFrame Q) (W : Q.Face) :
    Q.touches W (.inr (W.parent w.sub)) := by
  letI := T.faces_finite
  refine local_touch w.sub (W.subset_parent w.sub) ?_ (w.spokes _)
  rw [w.points]
  exact subset_closure (W.parent w.sub).anchor_mem

theorem IsFrame.old (w : T.IsFrame Q) (U : T.Face) (x : HalfVertices V E)
    (a : T.touches U x) : ∃ W : Q.Face, W.parent w.sub = U ∧ Q.touches W (.inl x) := by
  letI := T.faces_finite
  obtain ⟨W,s,t⟩ := Q.child_closure T.compact.isClosed w.sub U a
  refine ⟨W,W.parent_eq w.sub W.anchor_mem (s W.anchor_mem),?_⟩
  rw [touches,w.points]
  exact t

omit [Finite V] [Finite E] in
theorem IsFrame.old_boundary (w : T.IsFrame Q) {i : Pieces (univ : Set E)}
    {W : Q.Face} (m : Sum.inl i ∈ Q.boundary W) :
    i ∈ T.boundary (W.parent w.sub) := by
  obtain ⟨t,d,b⟩ := m
  have a : Q.curve (.inl i) t ∈ T.openArc i := (w.arcs i).subset ⟨_,d,rfl⟩
  obtain ⟨u,j,l⟩ := a
  exact ⟨u,j,l.symm ▸ closure_mono (W.subset_parent w.sub) b.1,
    fun r => (W.parent w.sub).outside (interior_subset r) (T.edge_mem i u)⟩

end
end Xu.UGraph.Representation
