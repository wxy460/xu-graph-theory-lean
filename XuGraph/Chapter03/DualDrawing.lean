import XuGraph.Chapter03.AllFaceStars
import XuGraph.Chapter03.GeometricDual

namespace Xu.UGraph.Representation
open Set unitInterval Pieces
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} (R : G.PlaneGraph)

theorem divided_all : (R.divided univ).carrier = R.carrier := by
  classical
  apply Subset.antisymm (R.divided_sub _)
  rintro z (⟨v,rfl⟩|m)
  · exact (R.divided univ).vertex_mem (.inl v)
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp m
  have reach (w : I) : R.arranged.curve e w ∈ (R.divided univ).carrier := by
    let i : ↥(univ : Set E) := ⟨e,trivial⟩
    have l : 0 ≤ w.val := w.property.1
    have u : w.val ≤ 1 := w.property.2
    by_cases h : w.val ≤ 1/2
    · let a : I := ⟨2*w.val,by constructor <;> linarith⟩
      have q : param (.inr (i,false) : Pieces univ) a = w := by
        apply Subtype.ext;rw [param_front];dsimp [a];ring
      rw [← q]
      exact (R.divided univ).edge_mem (.inr (i,false)) a
    let a : I := ⟨2*w.val-1,by constructor <;> linarith⟩
    have q : param (.inr (i,true) : Pieces univ) a = w := by
      apply Subtype.ext;rw [param_back];dsimp [a];ring
    rw [← q]
    exact (R.divided univ).edge_mem (.inr (i,true)) a
  have j := reach (R.direction e (G.startAt e) t)
  change R.directed e _ _ (G.at_pair e) _ ∈ _ at j
  rw [R.directed_apply] at j
  by_cases h : R.first e = G.startAt e <;> simpa [direction,h] using j

def splitFaces : R.Face ↪ (R.divided univ).Face where
  toFun U := U.parent (R.divided_sub univ)
  inj' := by
    intro U W h
    have a (D : R.Face) : (D.parent (R.divided_sub univ)).points = D.points :=
      Subset.antisymm (D.maximal (D.parent (R.divided_sub univ)).connected.isPreconnected
        ((D.parent (R.divided_sub univ)).outside.trans
          (compl_subset_compl.mpr R.divided_all.symm.subset))
        (D.subset_parent _ D.anchor_mem) D.anchor_mem) (D.subset_parent _)
    exact Region.ext ((a U).symm.trans ((congrArg Region.points h).trans (a W)))

variable [Finite V] [Finite E]

theorem split_touches {U : R.Face} {e : ↥(univ : Set E)} (i : e.val ∈ R.boundary U) :
    (R.divided univ).touches (R.splitFaces U) (.inr e) := by
  apply closure_mono (U.subset_parent (R.divided_sub univ))
  change R.directed e.val _ _ (G.at_pair e.val) mid ∈ _
  rw [R.directed_apply]
  exact R.open_arc_closure i (R.direction_inside _ _ mid_inside)

theorem dual_planar : R.dual.Planar := by
  classical
  letI := R.faces_finite
  let S := (univ : Set E)
  obtain ⟨T,a,_,f,h⟩ := (R.divided S).prepare_distinct
    (G.divided_loopless _ (fun _ _ => trivial))
  letI := T.faces_finite
  obtain ⟨D,L,w,p,_,b⟩ := T.all_stars a
  let φ : R.Face ⊕ ↥S ↪ (V ⊕ ↥S) ⊕ T.Face := {
    toFun := Sum.elim (fun U => .inr (f (R.splitFaces U))) (fun e => .inl (.inr e))
    inj' := by
      rintro (U|e) (W|d) j
      · exact congrArg Sum.inl (R.splitFaces.injective (f.injective (Sum.inr.inj j)))
      · contradiction
      · contradiction
      exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj j)) }
  have q (U : R.Face) (i : ↥S) (k : R.dual.Inc i.val U) :
      L.Adj (φ (.inl U)) (φ (.inr i)) :=
    b _ _ (h _ _ (R.split_touches ((R.dual_inc _ _).mp k)))
  apply (R.dual.embeds_subdivision_iff S).mp
  apply p.of_loopless_adj φ
  rintro x y _ ⟨d,t⟩
  have adj : L.Adj (φ (R.dual.partStart S d)) (φ (R.dual.partFinish S d)) := by
    rcases d with i|⟨i,_|_⟩
    · exact (i.property trivial).elim
    · exact q _ i (by rw [Inc,← R.dual.at_pair];exact Sym2.mem_mk_left ..)
    exact L.adj_symm (q _ i (by rw [Inc,← R.dual.at_pair];exact Sym2.mem_mk_right ..))
  change s(R.dual.partStart S d,R.dual.partFinish S d) = s(x,y) at t
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact adj
  exact L.adj_symm adj

end
end Xu.UGraph.Representation
