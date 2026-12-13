import XuGraph.Chapter04.Augment

namespace Xu.CapacityNetwork
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (N : CapacityNetwork V E) {f : E → ℝ}

theorem route_nonempty (p : N.graph.paired.DirectedWalk N.source N.sink) :
    p.edges.toFinset.Nonempty := by
  have a {x y : V} (q : N.graph.paired.DirectedWalk x y) (n : x ≠ y) : q.edges.toFinset.Nonempty := by
    cases q with
    | nil => contradiction
    | cons i _ _ => exact ⟨i,List.mem_toFinset.mpr List.mem_cons_self⟩
  exact a p N.distinct

def bottleneck (f : E → ℝ) (p : N.graph.paired.DirectedWalk N.source N.sink) : ℝ :=
  (p.edges.toFinset.image (N.residual f)).min' ((N.route_nonempty p).image _)

theorem bottleneck_pos {p : N.graph.paired.DirectedWalk N.source N.sink}
    (h : N.Augmenting f p) : 0 < N.bottleneck f p := by
  apply (lt_min'_iff _ _).mpr
  intro r i
  obtain ⟨e,a,rfl⟩ := mem_image.mp i
  exact h.2 _ (List.mem_toFinset.mp a)

theorem bottleneck_le (f : E → ℝ) (p : N.graph.paired.DirectedWalk N.source N.sink)
    (i) (m : i ∈ p.edges) : N.bottleneck f p ≤ N.residual f i :=
  min'_le _ _ (mem_image_of_mem _ (List.mem_toFinset.mpr m))

theorem bottleneck_attained (f : E → ℝ) (p : N.graph.paired.DirectedWalk N.source N.sink) :
    ∃ i ∈ p.edges, N.residual f i = N.bottleneck f p := by
  obtain ⟨e,a,t⟩ := mem_image.mp (min'_mem (p.edges.toFinset.image (N.residual f))
    ((N.route_nonempty p).image _))
  exact ⟨e,List.mem_toFinset.mp a,t⟩

def augment (f : E → ℝ) (p : N.graph.paired.DirectedWalk N.source N.sink) :=
  adjust f p.edges.toFinset (N.bottleneck f p)

variable [Fintype E] [DecidableEq V]

theorem augmented {p : N.graph.paired.DirectedWalk N.source N.sink} (h : N.Flow f)
    (a : N.Augmenting f p) : N.Flow (N.augment f p) ∧
    N.value (N.augment f p) = N.value f + N.bottleneck f p :=
  N.augmentation h (p.simple_path N.graph.paired.compatible a.1).1
    (N.bottleneck_pos a).le (N.bottleneck_le f p)

theorem bottleneck_nat (i : N.Integral) (h : N.IntegralFlow f)
    (p : N.graph.paired.DirectedWalk N.source N.sink) : ∃ k : ℕ, N.bottleneck f p = k := by
  obtain ⟨⟨e,b⟩,_,u⟩ := N.bottleneck_attained f p
  rw [← u]
  cases b
  · obtain ⟨m,r⟩ := i e
    obtain ⟨l,g⟩ := h.2 e
    have v := (h.1.1 e).2
    rw [g,r] at v
    exact ⟨m-l,by simp [residual,g,r,Nat.cast_sub (Nat.cast_le.mp v)]⟩
  exact h.2 e

theorem integer_augment (i : N.Integral) (h : N.IntegralFlow f)
    {p : N.graph.paired.DirectedWalk N.source N.sink} (a : N.Augmenting f p) :
    N.IntegralFlow (N.augment f p) := by
  have k := (N.augmented h.1 a).1
  refine ⟨k,?_⟩
  obtain ⟨l,t⟩ := N.bottleneck_nat i h p
  unfold augment at k ⊢
  rw [t] at k ⊢
  exact adjust_int h.2 (fun e => (k.1 e).1)

theorem no_path (h : N.Maximum f) : ¬N.Augmentable f := by
  rintro ⟨p,a⟩
  obtain ⟨t,b⟩ := N.augmented h.1 a
  exact (h.2 _ t).not_gt (by rw [b];exact lt_add_of_pos_right _ (N.bottleneck_pos a))

variable [Fintype V]

theorem tight_cut (h : N.Flow f) (k : ¬N.Augmentable f) :
    N.value f = N.capacity (N.reachableCut f k) :=
  (N.equality_iff h _).mpr (N.reachable_tight h.1)

theorem maximum_iff (h : N.Flow f) : N.Maximum f ↔ ¬N.Augmentable f :=
  ⟨N.no_path,fun k => (N.optimal_of_equal f h _ (N.tight_cut h k)).1⟩

theorem max_flow_min_cut : N.MaxFlowMinCut := by
  obtain ⟨f,m⟩ := N.maximum_exists
  have t := N.tight_cut m.1 (N.no_path m)
  exact ⟨_,_,m,(N.optimal_of_equal _ m.1 _ t).2,t⟩

theorem integral_max_flow (i : N.Integral) :
    ∃ f C, N.IntegralFlow f ∧ N.Maximum f ∧ N.Minimum C ∧ N.value f = N.capacity C := by
  obtain ⟨f,h,m⟩ := N.best_integer i
  have n : ¬N.Augmentable f := by
    rintro ⟨p,a⟩
    have t := m _ (N.integer_augment i h a)
    rw [(N.augmented h.1 a).2] at t
    exact t.not_gt (lt_add_of_pos_right _ (N.bottleneck_pos a))
  have t := N.tight_cut h.1 n
  obtain ⟨u,v⟩ := N.optimal_of_equal _ h.1 _ t
  exact ⟨_,_,h,u,v,t⟩

theorem equal_iff_optimal (h : N.Flow f) (C : N.Cut) :
    N.value f = N.capacity C ↔ N.Maximum f ∧ N.Minimum C := by
  refine ⟨N.optimal_of_equal _ h _,fun g => ?_⟩
  obtain ⟨p,B,t,_,u⟩ := N.max_flow_min_cut
  exact (N.weak_duality _ h _).antisymm ((g.2 B).trans (u.ge.trans (g.1.2 p t.1)))

theorem tight_iff_optimal (h : N.Flow f) (C : N.Cut) :
    N.Tight f C.side ↔ N.Maximum f ∧ N.Minimum C :=
  (N.equality_iff h C).symm.trans (N.equal_iff_optimal h C)

theorem minimum_lattice {C B : N.Cut} (c : N.Minimum C) (b : N.Minimum B) :
    N.Minimum (C.join N B) ∧ N.Minimum (C.meet N B) := by
  obtain ⟨f,m⟩ := N.maximum_exists
  have h := (N.tight_iff_optimal m.1 C).mpr ⟨m,c⟩
  have k := (N.tight_iff_optimal m.1 B).mpr ⟨m,b⟩
  exact ⟨((N.tight_iff_optimal m.1 _).mp (N.tight_union h k)).2,
    ((N.tight_iff_optimal m.1 _).mp (N.tight_inter h k)).2⟩

end
end Xu.CapacityNetwork
