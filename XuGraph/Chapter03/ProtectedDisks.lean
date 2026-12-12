import XuGraph.Chapter03.BranchFaces

namespace Xu.UGraph.Representation
open Set Metric unitInterval
noncomputable section
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def early (e : E) := R.curve e '' Iic Pieces.mid
def late (e : E) := R.curve e '' Ici Pieces.mid

theorem halves (e : E) : range (R.curve e) = R.early e ∪ R.late e := by
  rw [early,late,← image_union]
  ext z
  simp only [mem_image,mem_range,mem_union,mem_Iic,mem_Ici,le_total,true_and]

theorem early_closed (e : E) : IsClosed (R.early e) :=
  (isClosed_Iic.isCompact.image (R.curve e).continuous).isClosed

theorem late_closed (e : E) : IsClosed (R.late e) :=
  (isClosed_Ici.isCompact.image (R.curve e).continuous).isClosed

structure Protected (D : Disks R.point) : Prop where
  front : ∀ e v, v ≠ R.first e → Disjoint (R.early e) (closedBall (R.point v) (D.r v))
  back : ∀ e v, v ≠ R.last e → Disjoint (R.late e) (closedBall (R.point v) (D.r v))

theorem protected_disks [Finite V] [Finite E] : ∃ D, R.Protected D := by
  let F (v : V) := ⋃ e : {e // v ≠ R.first e}, R.early e.val
  let B (v : V) := ⋃ e : {e // v ≠ R.last e}, R.late e.val
  have c (v : V) : IsClosed (F v ∪ B v) :=
    (isClosed_iUnion_of_finite (fun e : {e // v ≠ R.first e} => R.early_closed e.val)).union
      (isClosed_iUnion_of_finite (fun e : {e // v ≠ R.last e} => R.late_closed e.val))
  have n (v : V) : R.point v ∉ F v ∪ B v := by
    rintro (h|h)
    · obtain ⟨e,t,k,r⟩ := mem_iUnion.mp h
      rcases split_time t with rfl|rfl|q
      · exact e.property (R.point.injective (r.symm.trans (R.curve _).source))
      · exact Pieces.mid_inside.2.not_ge k
      exact R.avoids _ _ q v r
    obtain ⟨e,t,k,r⟩ := mem_iUnion.mp h
    rcases split_time t with rfl|rfl|q
    · exact Pieces.mid_inside.1.not_ge k
    · exact e.property (R.point.injective (r.symm.trans (R.curve _).target))
    exact R.avoids _ _ q v r
  obtain ⟨D,a⟩ := Disks.avoiding R.point (fun v => F v ∪ B v) c n
  refine ⟨D,fun e v k => (a v).mono_left ?_,fun e v k => (a v).mono_left ?_⟩
  · exact fun z h => .inl (mem_iUnion.mpr ⟨⟨e,k⟩,h⟩)
  exact fun z h => .inr (mem_iUnion.mpr ⟨⟨e,k⟩,h⟩)

variable {R} {D : Disks R.point}

theorem Protected.other (h : R.Protected D) (e : E) :
    D.avoidsOther (range (R.curve e)) (R.first e) (R.last e) := by
  intro v a b
  rw [R.halves,disjoint_union_left]
  exact ⟨h.front e v a,h.back e v b⟩

theorem Protected.mid_out (h : R.Protected D) {e : E} (ne : R.first e ≠ R.last e)
    (v : V) : R.curve e Pieces.mid ∉ closedBall (R.point v) (D.r v) := by
  by_cases b : v = R.first e
  · subst v
    exact disjoint_left.mp (h.back e _ ne) ⟨_,self_mem_Ici,rfl⟩
  exact disjoint_left.mp (h.front e _ b) ⟨_,self_mem_Iic,rfl⟩

def Adjusted (R T : G.PlaneGraph) (D : Disks R.point) :=
  T.point = R.point ∧ ∀ e, range (T.curve e) ⊆
    (R.early e ∪ closedBall (R.point (R.first e)) (D.r (R.first e))) ∪
    (R.late e ∪ closedBall (R.point (R.last e)) (D.r (R.last e)))

theorem Protected.adjusted (h : R.Protected D) {T : G.PlaneGraph} {A : Disks R.point}
    (l : ∀ v, A.r v ≤ D.r v) (q : T.point = R.point)
    (k : ∀ e, range (T.curve e) ⊆ A.corridor (range (R.curve e))) : R.Adjusted T D := by
  refine ⟨q,fun e z m => ?_⟩
  rcases k e m with ⟨a,_⟩|⟨v,w,⟨a,_⟩,b,_,r⟩
  · rw [R.halves] at a
    exact a.elim (fun u => .inl (.inl u)) (fun u => .inr (.inl u))
  have j := closedBall_subset_closedBall (l v) (ball_subset_closedBall r)
  by_cases p : v = R.first e
  · subst v; exact .inl (.inr j)
  by_cases o : v = R.last e
  · subst v; exact .inr (.inr j)
  exact (disjoint_left.mp (h.other e v p o) a
    (closedBall_subset_closedBall (l _) (sphere_subset_closedBall b))).elim

theorem Protected.mid_preserved (h : R.Protected D) {T : G.PlaneGraph} (k : R.Adjusted T D)
    {e : E} (n : R.first e ≠ R.last e) :
    R.curve e Pieces.mid ∈ range (T.curve e) := by
  let A := closedBall (R.point (R.first e)) (D.r (R.first e))
  let B := closedBall (R.point (R.last e)) (D.r (R.last e))
  have point (v : V) (i : G.Inc e v) : R.point v ∈ range (T.curve e) := by
    rw [← k.1]; exact T.incident_point i
  have a := point (R.first e) (by rw [Inc,← R.endpoints];simp)
  have b := point (R.last e) (by rw [Inc,← R.endpoints];simp)
  obtain ⟨z,m,r,s⟩ := isPreconnected_closed_iff.mp (isPreconnected_range (T.curve e).continuous)
    (R.early e ∪ A) (R.late e ∪ B) ((R.early_closed e).union isClosed_closedBall)
    ((R.late_closed e).union isClosed_closedBall) (k.2 e)
    ⟨_,a,.inr (mem_closedBall_self (D.pos _).le)⟩ ⟨_,b,.inr (mem_closedBall_self (D.pos _).le)⟩
  rcases r with r|r <;> rcases s with s|s
  · obtain ⟨t,u,rfl⟩ := r
    obtain ⟨w,v,q⟩ := s
    obtain rfl := R.curve_inj n q
    have eq := le_antisymm (mem_Iic.mp u) (mem_Ici.mp v)
    exact eq ▸ m
  · exact (disjoint_left.mp (h.front e _ n.symm) r s).elim
  · exact (disjoint_left.mp (h.back e _ n) s r).elim
  exact (disjoint_left.mp (D.separate _ _ n) r s).elim

end
end Xu.UGraph.Representation
