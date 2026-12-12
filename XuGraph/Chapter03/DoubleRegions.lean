import XuGraph.Chapter03.FoldRegion

namespace Xu.UGraph.Representation
open Set unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E} [Finite V] [Fintype E]
    {R : G.PlaneGraph} {T : (G.subdivide univ).PlaneGraph}
    {Q : T.frame.PlaneGraph} {S : (R.dual.subdivide univ).PlaneGraph}

structure Routing (Q : T.frame.PlaneGraph) (S : (R.dual.subdivide univ).PlaneGraph)
    (φ : R.Face ≃ T.Face) : Prop where
  pts : ∀ x, S.point x = Q.point (pinMap φ x)
  faces : ∃ W : E → Bool → Q.Face, (∀ e, W e false ≠ W e true) ∧
    ∀ e b, S.openArc (half e b) ⊆ (W e b).points

namespace Routing
variable {φ : R.Face ≃ T.Face} (r : Routing Q S φ)
include r

theorem joint {z : ℂ} (m : z ∈ S.folded.carrier) (k : z ∈ Q.carrier) :
    ∃ v, z = Q.point (pinMap φ v) := by
  have old : z ∈ range S.point := by
    rcases S.folded_sub m with p|p
    · exact p
    obtain ⟨i,t,g⟩ := mem_iUnion.mp p
    rcases split_time t with h|h|h
    · exact ⟨_,(S.curve i).source.symm.trans (by rwa [h] at g)⟩
    · exact ⟨_,(S.curve i).target.symm.trans (by rwa [h] at g)⟩
    obtain ⟨W,_,b⟩ := r.faces
    rw [← arm_half i] at g
    exact ((W _ _).outside (b (arm i).1 (arm i).2 ⟨t,h,g⟩) k).elim
  obtain ⟨v,p⟩ := old
  exact ⟨v,p.symm.trans (r.pts _)⟩

theorem old_out (x : V) : Q.point (.inl (.inl x)) ∉ S.folded.carrier := by
  intro h
  obtain ⟨v|e,k⟩ := r.joint h (Q.vertex_mem _)
  · exact Sum.inl_ne_inr (Q.point.injective k)
  exact Sum.inl_ne_inr (Sum.inl.inj (Q.point.injective k))

theorem free (i) : Q.openArc i ⊆ S.folded.carrierᶜ := by
  intro z m g
  obtain ⟨x,h⟩ := r.joint g (Q.arc_on _ m)
  obtain ⟨t,b,rfl⟩ := m
  exact Q.avoids _ _ b _ h

theorem mark_on (e : E) : Q.point (.inl (mark V e)) ∈ S.folded.openArc e := by
  rw [← show S.point (mark R.Face e) = Q.point (.inl (mark V e)) from r.pts _]
  exact S.mark_in_fold _

theorem old_inc {Y : S.folded.Face} {x : V} {e : E}
    (u : Q.point (.inl (.inl x)) ∈ Y.points) (j : G.Inc e x) : e ∈ S.folded.boundary Y := by
  letI := R.faces_finite
  have b : ∃ k, x = G.endAt e k := by
    rw [Inc,← G.at_pair,Sym2.mem_iff] at j
    exact j.elim (fun p => ⟨false,p⟩) (fun p => ⟨true,p⟩)
  obtain ⟨k,rfl⟩ := b
  have c := Q.region_of_arc (r.free (.inl (half e k))) (x := .inl (.inl (G.endAt e k)))
    (by rw [Inc,T.frame_half];simp) S.folded.compact.isClosed u
  have v := Q.inc_closure c (x := .inl (mark V e)) (by rw [Inc,T.frame_half];simp)
  obtain ⟨t,d,h⟩ := r.mark_on e
  exact ⟨t,d,h.symm ▸ v,fun p => Y.outside (interior_subset p) (S.folded.edge_mem e t)⟩

theorem avoids {Y : S.folded.Face} (n : ∀ x, Q.point (.inl (.inl x)) ∉ Y.points) :
    Y.points ⊆ Q.carrierᶜ := by
  letI := R.faces_finite
  have v (x) : Q.point x ∉ Y.points := by
    rcases x with (x|⟨e,_⟩)|U
    · exact n x
    · exact fun t => Y.outside t (S.folded.arc_on e (r.mark_on e))
    obtain ⟨B,rfl⟩ := φ.surjective U
    intro t
    have p : S.point (.inl B) ∈ S.folded.carrier := S.folded.vertex_mem B
    rw [r.pts] at p
    exact Y.outside t p
  rintro z y (⟨x,rfl⟩|g)
  · exact v x y
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp g
  rcases split_time t with rfl|rfl|l
  · exact v _ ((Q.curve i).source ▸ y)
  · exact v _ ((Q.curve i).target ▸ y)
  have a : Q.openArc i ⊆ Y.points :=
    Y.maximal (isPreconnected_Ioo.image _ (Q.curve i).continuous.continuousOn)
      (r.free i) ⟨_,l,rfl⟩ y
  have p : ∃ x, T.frame.Inc i (.inl (.inl x)) := by
    rcases i with j|j
    · rw [← arm_half j]
      exact ⟨_,by rw [Inc,T.frame_half];exact Sym2.mem_mk_left _ _⟩
    exact ⟨j.val.2,Sym2.mem_mk_right _ _⟩
  obtain ⟨x,b⟩ := p
  exact n x (Y.closure_out S.folded.compact.isClosed (Q.inc_closure a b) (r.old_out x))

theorem covers (h : 2 ≤ S.folded.faceCount) (Y : S.folded.Face) :
    ∃ x, Q.point (.inl (.inl x)) ∈ Y.points := by
  classical
  letI := T.faces_finite
  letI := R.faces_finite
  by_contra! n
  let A := Region.atPoint (r.avoids n Y.anchor_mem)
  have a := A.maximal Y.connected.isPreconnected (r.avoids n) Y.anchor_mem (Region.contains _)
  obtain ⟨C,l,k⟩ := S.folded.boundary_cycle h Y
  obtain ⟨e,m⟩ := k.nonempty
  obtain ⟨W,d,b⟩ := r.faces
  have t (u : Bool) : W e u = A := by
    obtain ⟨z,i⟩ := S.arc_nonempty (half e u)
    have v := b e u i
    have j := S.fold_boundary (Set.mem_toFinset.mp (l m)) u i
    exact (W e u).eq_of_mem A v (A.closure_out Q.compact.isClosed (closure_mono a j)
      ((W e u).outside v))
  exact d e ((t false).trans (t true).symm)

end Routing
end
end Xu.UGraph.Representation
