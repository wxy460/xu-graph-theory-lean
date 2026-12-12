import XuGraph.Chapter03.FoldDrawing
import XuGraph.Chapter03.PlaneDensity

namespace Xu
open Set Metric
noncomputable section

def Clear (K : Set ℂ) (p q : ℂ) := p ≠ q ∧ ∀ z ∈ segment ℝ p q, z ∈ K → z = p

namespace Disks
variable {V : Type*} {P : V ↪ ℂ} (D : Disks P)

theorem resize (v : V) (q : ℂ) (n : q ≠ P v) (m : q ∈ ball (P v) (D.r v)) :
    ∃ T : Disks P, q ∈ sphere (P v) (T.r v) ∧ ∀ w, T.r w ≤ D.r w := by
  classical
  let d (w : V) := if w = v then dist q (P v) else D.r w
  have pos (w : V) : 0 < d w := by
    unfold d;split
    · exact dist_pos.mpr n
    exact D.pos w
  have le (w : V) : d w ≤ D.r w := by
    unfold d;split
    next e => subst w;exact (mem_ball.mp m).le
    exact le_rfl
  exact ⟨⟨d,pos,fun x y h => (D.separate x y h).mono (closedBall_subset_closedBall (le x))
    (closedBall_subset_closedBall (le y))⟩,mem_sphere.mpr (by simp [d]),le⟩

theorem free_sphere {v : V} {q : ℂ} (h : q ∈ sphere (P v) (D.r v)) : q ∈ D.free := by
  intro w t
  by_cases n : v = w
  · subst w;exact (mem_ball.mp t).ne (mem_sphere.mp h)
  exact disjoint_left.mp (D.separate v w n) (sphere_subset_closedBall h) (ball_subset_closedBall t)

theorem wire_avoids {v : V} {q z : ℂ} (h : q ∈ sphere (P v) (D.r v))
    (a : z ∈ segment ℝ (P v) q) (n : z ≠ P v) (w : V) : z ≠ P w := by
  rintro rfl
  have b : P w ∈ closedBall (P v) (D.r v) := by
    rcases radial_segment (D.pos v) h a with e|m
    · exact e.symm ▸ sphere_subset_closedBall h
    exact ball_subset_closedBall m
  exact disjoint_left.mp (D.separate v w (fun e => n (congrArg P e.symm))) b
    (mem_closedBall_self (D.pos w).le)
end Disks

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

include R

theorem accessible_loopless (v : V) (l : ∀ e, ¬G.Loop e) :
    ∃ (T : G.PlaneGraph) (q : ℂ), Clear T.carrier (T.point v) q := by
  obtain ⟨D,b⟩ := R.vertex_disks
  obtain ⟨q,h,m⟩ := R.complement_dense.exists_mem_open isOpen_ball
    (show (ball (R.point v) (D.r v)).Nonempty from ⟨_,mem_ball_self (D.pos v)⟩)
  have n : q ≠ R.point v := fun eq => h (eq.symm ▸ R.vertex_mem v)
  obtain ⟨U,s,r⟩ := D.resize v q n m
  have ne (e : E) : R.first e ≠ R.last e := by
    intro k
    apply l e
    rwa [Loop,← R.endpoints,Sym2.mk_isDiag_iff]
  obtain ⟨T,f,t⟩ := U.realize R.first R.last (fun e => range (R.curve e)) R.endpoints ne
    (fun e => ⟨_,mem_closedBall_self (U.pos _).le,_,mem_closedBall_self (U.pos _).le,
      .inr ⟨R.curve e,R.curve_inj (ne e),Subset.rfl⟩⟩)
    (fun e w i j => (b e w i j).mono_right (closedBall_subset_closedBall (r w)))
    (fun _ _ _ a => R.free_unique U a)
  refine ⟨T,q,?_⟩
  rw [f]
  refine ⟨n.symm,fun z a k => ?_⟩
  by_contra p
  have w := U.wire_avoids s a p
  rcases k with ⟨u,eq⟩|k
  · rw [f] at eq;exact w _ eq.symm
  obtain ⟨e,j⟩ := mem_iUnion.mp k
  have c := U.wire_segment (K := {q}) ⟨rfl,U.free_sphere s⟩ s a
  obtain ⟨y,_,i,g⟩ := U.exclusive c (t e j) w
  obtain rfl : y = q := i
  obtain ⟨u,rfl⟩ := g
  exact h (R.edge_mem _ _)

theorem accessible (v : V) :
    ∃ (T : G.PlaneGraph) (q : ℂ), Clear T.carrier (T.point v) q := by
  obtain ⟨U,q,n,h⟩ := (R.divided univ).accessible_loopless (.inl v)
    (G.divided_loopless univ (fun _ _ => trivial))
  exact ⟨U.folded,q,n,fun _ m k => h _ m (U.folded_sub k)⟩

end UGraph.Representation
end
end Xu
