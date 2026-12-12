import XuGraph.Chapter03.DiskDrawing

namespace Xu
open Set Metric unitInterval Topology
noncomputable section

namespace Disks
variable {V : Type*} {P : V ↪ ℂ}

theorem avoid_set (x : ℂ) (K : Set ℂ) (c : IsClosed K) (m : x ∉ K) :
    ∃ r > 0, Disjoint K (closedBall x r) := by
  obtain ⟨r,p,h⟩ := nhds_basis_closedBall.mem_iff.mp (c.isOpen_compl.mem_nhds m)
  exact ⟨r,p,disjoint_left.mpr fun _ t n => h n t⟩

theorem avoiding (P : V ↪ ℂ) [Finite V] (K : V → Set ℂ)
    (c : ∀ v, IsClosed (K v)) (m : ∀ v, P v ∉ K v) :
    ∃ D : Disks P, ∀ v, Disjoint (K v) (closedBall (P v) (D.r v)) := by
  let A (v : V) := range fun w : {i : V // i ≠ v} => P w.val
  have cl (v : V) : IsClosed (K v ∪ A v) := (c v).union (finite_range _).isClosed
  have n (v : V) : P v ∉ K v ∪ A v := by
    rintro (a|⟨w,e⟩)
    · exact m v a
    exact w.property (P.injective e)
  choose r p h using fun v => avoid_set (P v) _ (cl v) (n v)
  have bound (v w : V) (ne : v ≠ w) : r v < dist (P w) (P v) :=
    lt_of_not_ge fun e => disjoint_left.mp (h v) (.inr ⟨⟨w,ne.symm⟩,rfl⟩) (mem_closedBall.mpr e)
  have sep (v w : V) (ne : v ≠ w) : r v / 2 + r w / 2 < dist (P v) (P w) := by
    have a := bound v w ne
    have b := bound w v ne.symm
    rw [dist_comm] at a
    linarith
  refine ⟨⟨fun v => r v / 2,fun v => half_pos (p v),
    fun v w a => closedBall_disjoint_closedBall (sep v w a)⟩,fun v => ?_⟩
  exact (h v).mono subset_union_left (closedBall_subset_closedBall (half_le_self (p v).le))

theorem shrink (D : Disks P) (x y : V) {K : Set ℂ} (c : IsClosed K) (m : ∀ v, P v ∉ K) :
    ∃ T : Disks P, T.r x = D.r x ∧ T.r y = D.r y ∧
      (∀ v, T.r v ≤ D.r v) ∧ T.avoidsOther K x y := by
  classical
  choose s p h using fun v => avoid_set (P v) K c (m v)
  let d v := if v = x ∨ v = y then D.r v else min (D.r v) (s v)
  have z (v : V) : 0 < d v := by
    unfold d
    split
    · exact D.pos v
    exact lt_min (D.pos v) (p v)
  have l (v : V) : d v ≤ D.r v := by unfold d;split <;> simp
  let T : Disks P := ⟨d,z,fun v w n => (D.separate v w n).mono
    (closedBall_subset_closedBall (l v)) (closedBall_subset_closedBall (l w))⟩
  refine ⟨T,by simp [T,d],by simp [T,d],l,fun v a b => ?_⟩
  exact (h v).mono_right (closedBall_subset_closedBall (by simp [T,d,a,b]))

end Disks

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph)

def remote (v : V) := ⋃ e : {i : E // v ≠ R.first i ∧ v ≠ R.last i}, range (R.curve e.val)

theorem range_at {e : E} {v : V} (h : R.point v ∈ range (R.curve e)) :
    v = R.first e ∨ v = R.last e := by
  obtain ⟨t,m⟩ := h
  rcases split_time t with rfl|rfl|a
  · exact .inl (R.point.injective (m.symm.trans (R.curve e).source))
  · exact .inr (R.point.injective (m.symm.trans (R.curve e).target))
  exact (R.avoids e _ a v m).elim

theorem remote_out (v : V) : R.point v ∉ R.remote v := by
  intro m
  obtain ⟨e,t⟩ := mem_iUnion.mp m
  exact (R.range_at t).elim e.property.1 e.property.2

theorem remote_closed [Finite E] (v : V) : IsClosed (R.remote v) :=
  (isCompact_iUnion (fun _ => isCompact_range (R.curve _).continuous)).isClosed

theorem vertex_disks [Finite V] [Finite E] : ∃ D : Disks R.point,
    ∀ e, D.avoidsOther (range (R.curve e)) (R.first e) (R.last e) := by
  obtain ⟨D,m⟩ := Disks.avoiding R.point R.remote R.remote_closed R.remote_out
  refine ⟨D,fun e v h k => (m v).mono_left ?_⟩
  exact subset_iUnion (fun i : {i : E // v ≠ R.first i ∧ v ≠ R.last i} =>
    range (R.curve i.val)) ⟨e,h,k⟩

theorem curve_inj {e : E} (n : R.first e ≠ R.last e) :
    Function.Injective (R.curve e) := by
  intro t u h
  rcases split_time t with rfl|rfl|p
  · rcases split_time u with rfl|rfl|q
    · rfl
    · rw [(R.curve e).source,(R.curve e).target] at h
      exact (n (R.point.injective h)).elim
    exact (R.unique _ _ q _ _ h.symm).2.symm
  · rcases split_time u with rfl|rfl|q
    · rw [(R.curve e).source,(R.curve e).target] at h
      exact (n (R.point.injective h.symm)).elim
    · rfl
    exact (R.unique _ _ q _ _ h.symm).2.symm
  exact (R.unique _ _ p _ _ h).2

theorem free_unique (D : Disks R.point) {z : ℂ} (m : z ∈ D.free)
    {e f : E} (h : z ∈ range (R.curve e) ∩ range (R.curve f)) : e = f := by
  obtain ⟨⟨t,rfl⟩,u,k⟩ := h
  rcases split_time t with rfl|rfl|a
  · exact (D.free_not_point m _ (R.curve e).source).elim
  · exact (D.free_not_point m _ (R.curve e).target).elim
  exact (R.unique _ _ a _ _ k.symm).1

end UGraph.Representation
end
end Xu
