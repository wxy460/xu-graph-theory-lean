import XuGraph.Chapter04.MeanCycles

namespace Xu.CostNetwork
open Finset Relation
variable {V E : Type*} [DecidableEq E] (C : CostNetwork V E) {f g : E → ℝ}

def Cancel (g f : E → ℝ) :=
  ∃ x, ∃ p : C.walk x x, ∃ h : C.AugmentingCycle f p,
    C.charge p < 0 ∧ g = C.revise f p (C.room f p h.1)

def ByMean (r : ℝ) (g f : E → ℝ) :=
  ∃ x, ∃ p : C.walk x x, ∃ h : C.LeastMean f p,
    C.mean p = r ∧ g = C.revise f p (C.room f p h.1.1)

def Klein (g f : E → ℝ) := ∃ r, C.ByMean r g f

theorem klein_cancel (h : C.Klein g f) : C.Cancel g f := by
  obtain ⟨_,x,p,a,_,rfl⟩ := h
  exact ⟨x,p,a.1,a.2.1,rfl⟩

theorem cancel_iff : (∃ g, C.Cancel g f) ↔ C.Profitable f := by
  constructor
  · rintro ⟨_,x,p,h,c,_⟩
    exact ⟨x,p,h,c⟩
  rintro ⟨x,p,h,c⟩
  exact ⟨_,x,p,h,c,rfl⟩

variable [Fintype E]

theorem klein_iff : (∃ g, C.Klein g f) ↔ C.Profitable f := by
  refine ⟨fun ⟨g,h⟩ => C.cancel_iff.mp ⟨g,C.klein_cancel h⟩,fun b => ?_⟩
  obtain ⟨x,p,h⟩ := C.least_mean_exists b
  exact ⟨_,_,x,p,h,rfl,rfl⟩

theorem klein_terminates : WellFounded C.Klein := by
  apply finite_phases C.ByMean
  · apply C.finite_means.subset
    rintro _ ⟨_,_,x,p,h,rfl,_⟩
    exact ⟨x,p,List.Nodup.of_map _ h.1.2.1.1,rfl⟩
  rintro _ _ f ⟨x,p,h,rfl,rfl⟩
  obtain ⟨π,m⟩ := C.shifted_prices h
  refine ⟨C.Feasible (-C.mean p) π,fun u => (C.tightEdges (-C.mean p) π u).card,
    m,?_⟩
  rintro u a _ _ ⟨z,q,t,rfl,rfl⟩
  constructor
  · apply (C.shift_iff t.1.1 _).mp
    simpa using C.net.graph.paired.potential_lower _ _ a q t.1.2.2
  intro eq
  have b : π z = π z + q.pathWeight (C.shifted (-C.mean p)) := by
    rw [← eq,C.shift_zero t.1.1,add_zero]
  exact C.fewer_tight (neg_pos.mpr (C.mean_neg h)) a t.1.2 b
    ((C.augmenting_iff t.1.1 t.1.2.1).mp t.1).le (C.room_attained t.1.1)

theorem cheaper (h : C.Cancel g f) : C.cost g < C.cost f := by
  obtain ⟨x,p,t,b,rfl⟩ := h
  apply sub_neg.mp
  rw [C.charge_revision p (List.Nodup.of_map _ t.2.1.1)]
  exact mul_neg_of_pos_of_neg ((C.augmenting_iff t.1 t.2.1).mp t) b

variable [DecidableEq V]

theorem same_value (a : C.net.Flow f) (h : C.Cancel g f) :
    C.net.Flow g ∧ C.net.value g = C.net.value f := by
  obtain ⟨x,p,t,_,rfl⟩ := h
  exact C.preserve a t ((C.augmenting_iff t.1 t.2.1).mp t).le le_rfl

theorem still_maximum (a : C.net.Maximum f) (h : C.Cancel g f) : C.net.Maximum g := by
  obtain ⟨b,e⟩ := C.same_value a.1 h
  exact ⟨b,fun u i => (a.2 u i).trans e.ge⟩

theorem still_integral (i : C.net.Integral) (a : C.net.IntegralFlow f) (h : C.Cancel g f) :
    C.net.IntegralFlow g := by
  have v := (C.same_value a.1 h).1
  obtain ⟨x,p,t,_,rfl⟩ := h
  refine ⟨v,?_⟩
  obtain ⟨⟨j,b⟩,_,l⟩ := C.room_attained (f := f) t.1
  have z : ∃ k : ℕ, C.room f p t.1 = k := by
    rw [← l]
    cases b
    · obtain ⟨m,r⟩ := i j
      obtain ⟨n,u⟩ := a.2 j
      have w := (a.1.1 j).2
      rw [u,r] at w
      exact ⟨m-n,by simp [CapacityNetwork.residual,r,u,Nat.cast_sub (Nat.cast_le.mp w)]⟩
    exact a.2 j
  obtain ⟨k,e⟩ := z
  rw [e] at v ⊢
  exact CapacityNetwork.adjust_int a.2 (fun j => (v.1 j).1)

theorem integral_terminates (i : C.net.Integral) :
    WellFounded (fun g f => C.net.IntegralFlow f ∧ C.Cancel g f) := by
  classical
  let R := fun g f => C.net.IntegralFlow f ∧ C.Cancel g f
  have more (u) (b : ¬ Acc R u) : C.net.IntegralFlow u ∧ ∃ v, C.Cancel v u ∧ ¬ Acc R v := by
    by_contra! k
    exact b (Acc.intro _ fun v step => k step.1 v step.2)
  refine ⟨fun x => ?_⟩
  change Acc R x
  by_contra h
  let S := {u | ¬ Acc R u}
  have a : S.Finite := (C.net.finite_integral i).subset (fun u d => (more u d).1)
  obtain ⟨u,c,m⟩ := Set.exists_min_image S C.cost a ⟨x,h⟩
  obtain ⟨_,v,t,d⟩ := more u c
  exact (C.cheaper t).not_ge (m v d)

variable [Fintype V]

theorem cancel_stop (a : C.net.Maximum f) : (¬∃ g, C.Cancel g f) ↔ C.Optimal f := by
  rw [C.cancel_iff,C.profitable_iff,← C.cheapest_iff_no_negative a.1,Optimal,and_iff_right a]

theorem klein_result (a : C.net.Maximum f) (w : ReflTransGen C.Klein g f)
    (stop : ¬∃ v, C.Klein v g) : C.Optimal g := by
  have t : C.net.Maximum g := by
    clear stop
    induction w with
    | refl => exact a
    | tail _ l ih => exact ih (C.still_maximum a (C.klein_cancel l))
  exact (C.cancel_stop t).mp (by rw [C.cancel_iff,← C.klein_iff];exact stop)

theorem klein_correct (a : C.net.Maximum f) :
    ∃ g, ReflTransGen C.Klein g f ∧ C.Optimal g := by
  obtain ⟨g,w,t⟩ := finite_finish C.klein_terminates f
  exact ⟨g,w,C.klein_result a w t⟩

theorem integral_correct (i : C.net.Integral) (a : C.net.Maximum f) (b : C.net.IntegralFlow f) :
    ∃ g, ReflTransGen C.Cancel g f ∧ C.net.IntegralFlow g ∧ C.Optimal g := by
  obtain ⟨g,w,t⟩ := finite_finish (C.integral_terminates i) f
  have h : C.net.IntegralFlow g ∧ C.net.Maximum g := by
    clear t
    induction w with
    | refl => exact ⟨b,a⟩
    | tail _ l ih => exact ih (C.still_maximum a l.2) (C.still_integral i b l.2)
  refine ⟨g,w.mono (fun _ _ k => k.2),h.1,(C.cancel_stop h.2).mp ?_⟩
  exact fun ⟨v,e⟩ => t ⟨v,h.1,e⟩

end Xu.CostNetwork
