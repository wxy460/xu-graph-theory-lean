import XuGraph.Chapter03.DualFrame

namespace Xu.UGraph.Representation
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} (T : (G.subdivide univ).PlaneGraph)

theorem frame_half (e : E) (b : Bool) : T.frame.ends (.inl (half e b)) =
    s(.inl (.inl (G.endAt e b)),.inl (mark V e)) :=
  congrArg (Sym2.map Sum.inl) (G.half_ends e b)

theorem frame_nonbridge (e : E) (b : Bool) (U : T.Face)
    (h : ∀ k, T.touches U (.inl (G.endAt e k))) :
    ¬ T.frame.Bridge (.inl (half e b)) := by
  intro a
  obtain ⟨S,s⟩ := T.frame.bridge_cut a
  have r (k : Bool) : Sum.inr U ∈ S ↔ Sum.inl (.inl (G.endAt e k)) ∈ S := by
    let i : T.corners := ⟨(U,G.endAt e k),h k⟩
    have d : Sum.inr i ∉ T.frame.cut S := by rw [s];simp
    exact not_not.mp (mt (T.frame.sides (S := S) (show T.frame.ends (.inr i) =
      s(.inr U,.inl (.inl (G.endAt e k))) from rfl)).mpr d)
  have l : Sum.inl (half e (!b)) ∉ T.frame.cut S := by rw [s];simp [half]
  have q := not_not.mp (mt (T.frame.sides (S := S) (T.frame_half e (!b))).mpr l)
  exact (T.frame.sides (S := S) (T.frame_half e b)).mp (by rw [s];exact rfl)
    ((r b).symm.trans ((r (!b)).trans q))

variable {T} {Q : T.frame.PlaneGraph} [Finite V] [Finite E]

theorem IsFrame.pair (w : T.IsFrame Q) (e : E) (g : G.Bridge e) (U : T.Face)
    (h : ∀ k, T.touches U (.inl (G.endAt e k))) (m : T.touches U (mark V e)) :
    ∃ A B : Q.Face, A ≠ B ∧ A.parent w.sub = U ∧ B.parent w.sub = U ∧
      Q.touches A (.inl (mark V e)) ∧ Q.touches B (.inl (mark V e)) := by
  letI := T.faces_finite
  have j : (G.subdivide univ).Adj (mark V e) (.inl (G.endAt e false)) :=
    ⟨half e false,(G.half_ends _ _).trans Sym2.eq_swap⟩
  obtain ⟨i,l,d⟩ := T.edge_at_touch m Sum.inr_ne_inl j
  obtain ⟨b,rfl⟩ := half_of_inc d
  let k : Pieces (univ : Set E) ⊕ T.corners := .inl (half e b)
  have a : T.firstFace (half e b) = T.secondFace (half e b) :=
    (T.same_face _).mpr (T.bridge_single.mpr (half_cut g b))
  have r (W : Q.Face) (p : k ∈ Q.boundary W) : W.parent w.sub = U := by
    have x := (T.sides _ _).mp (w.old_boundary p)
    have y := (T.sides _ _).mp l
    rw [a,or_self] at x y
    exact x.trans y.symm
  have c : T.frame.Inc k (.inl (mark V e)) := by
    rw [Inc,show T.frame.ends k = _ from T.frame_half e b];simp
  exact ⟨Q.firstFace k,Q.secondFace k,mt (Q.same_face k).mp (T.frame_nonbridge e b U h),
    r _ (Q.first_mem _),r _ (Q.second_mem _),Q.touches_of_inc (Q.first_mem k) c,
    Q.touches_of_inc (Q.second_mem k) c⟩

theorem IsFrame.assign (w : T.IsFrame Q) (R : G.PlaneGraph) (σ : R.Face ≃ T.Face)
    (a : ∀ U x, R.touches U x → T.touches (σ U) (.inl x))
    (m : ∀ U e, e ∈ R.boundary U → T.touches (σ U) (mark V e)) :
    ∃ W : E → Bool → Q.Face, (∀ e, W e false ≠ W e true) ∧
      ∀ e b, (W e b).parent w.sub = σ (R.dual.endAt e b) ∧
        Q.touches (W e b) (.inl (mark V e)) := by
  suffices ∀ e, ∃ f : Bool → Q.Face, f false ≠ f true ∧
      ∀ b, (f b).parent w.sub = σ (R.dual.endAt e b) ∧ Q.touches (f b) (.inl (mark V e)) by
    choose W j k using this
    exact ⟨W,j,k⟩
  intro e
  have i (b : Bool) : e ∈ R.boundary (R.dual.endAt e b) :=
    (R.dual_inc _ _).mp (R.dual.half_mem _ _)
  by_cases d : R.dual.startAt e = R.dual.finishAt e
  · have g := (R.dual_loop e).mp (by rw [Loop,← R.dual.at_pair,Sym2.mk_isDiag_iff];exact d)
    obtain ⟨A,B,j,h,k,x,y⟩ := w.pair e g (σ (R.dual.startAt e))
      (fun l => a _ _ (R.touches_of_inc (i false) (G.half_mem e l))) (m _ _ (i false))
    refine ⟨fun b => if b then B else A,j,?_⟩
    rintro (_|_)
    · exact ⟨h,x⟩
    exact ⟨k.trans (congrArg σ d),y⟩
  choose f p t using fun b => w.old _ _ (m _ _ (i b))
  refine ⟨f,fun l => d (σ.injective ?_),fun b => ⟨p b,t b⟩⟩
  exact (p false).symm.trans ((congrArg (fun W : Q.Face => W.parent w.sub) l).trans (p true))

end
end Xu.UGraph.Representation
