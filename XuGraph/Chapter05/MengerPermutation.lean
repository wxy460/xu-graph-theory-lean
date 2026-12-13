import XuGraph.Chapter05.MengerBipartite

namespace Xu.DGraph.HallPath
open Set Sum
open scoped Classical
noncomputable section
variable {V E : Type*} {D : DGraph V E} {x y : V} {k : ℕ}
variable (e : Equiv.Perm (Port x y k))

def wiring : DGraph V (Port x y k) :=
  ⟨⟨x⟩,fun i => (src i,dst (e i))⟩

theorem has_port (p : (wiring e).DirectedWalk x y) (v : Mid x y) (i : v.val ∈ p.vertices) :
    inr v ∈ p.edges := by
  obtain ⟨l,r,_,_,a⟩ := p.split_at i
  rw [a,List.mem_append]
  right
  obtain ⟨w,m,z,t,b,_,h⟩ := r.leave (S := {v.val}) rfl (by simpa using v.property.2.symm)
  have j : src w = v.val := (show src w = z from congrArg Prod.fst h).trans t
  rcases w with a|u
  · exact (v.property.1 j.symm).elim
  rw [show u = v from Subtype.ext j] at m
  exact m

theorem project {a b : V} (r : ∀ i, link D i (e i)) (p : (wiring e).DirectedWalk a b) :
    ∃ q : D.DirectedWalk a b, q.vertices ⊆ p.vertices := by
  induction p with
  | nil => exact ⟨.nil _,List.Subset.refl _⟩
  | @cons a b c i u p ih =>
    obtain ⟨q,m⟩ := ih
    have l : src i = a := congrArg Prod.fst u
    have t : dst (e i) = b := congrArg Prod.snd u
    rcases r i with ⟨v,s,z⟩|h
    · rw [s] at l
      rw [z] at t
      obtain rfl : a = b := l.symm.trans t
      exact ⟨q,fun _ w => List.mem_cons_of_mem _ (m w)⟩
    rw [l,t] at h
    obtain ⟨g,w⟩ := h
    exact ⟨.cons g w q,List.cons_subset_cons _ m⟩

theorem project_path (r : ∀ i, link D i (e i)) (p : (wiring e).DirectedWalk x y) :
    ∃ q : D.DirectedWalk x y, q.Path ∧ q.vertices ⊆ p.vertices := by
  obtain ⟨u,s⟩ := project e r p
  obtain ⟨q,m,t,_⟩ := u.erase_repetitions
  exact ⟨q,q.simple_path D.compatible m,t.subset.trans s⟩

variable [Fintype V]

theorem net (v : V) : (wiring e).divergence (fun _ => 1) v =
    (if x = v then (k : ℝ) else 0) - (if y = v then (k : ℝ) else 0) := by
  rw [divergence,Finset.sum_sub_distrib]
  change (∑ i : Port x y k, if src i = v then (1 : ℝ) else 0) -
    (∑ i : Port x y k, if dst (e i) = v then (1 : ℝ) else 0) = _
  rw [Equiv.sum_comp e (fun j => if dst j = v then (1 : ℝ) else 0),
    Fintype.sum_sum_type,Fintype.sum_sum_type]
  change ((∑ _ : Fin k, if x = v then (1 : ℝ) else 0) +
      ∑ i : Mid x y, if i.val = v then (1 : ℝ) else 0) -
    ((∑ _ : Fin k, if y = v then (1 : ℝ) else 0) +
      ∑ i : Mid x y, if i.val = v then (1 : ℝ) else 0) = _
  rw [add_sub_add_right_eq_sub]
  by_cases s : x = v <;> by_cases t : y = v <;> simp [s,t]

theorem all_one (d : x ≠ y) : (wiring e).UnitFlow x y k (fun _ => 1) := by
  refine ⟨fun _ => .inr rfl,by simp [net,d.symm],fun v a b => ?_⟩
  simp [net,a.symm,b.symm]

theorem to_paths (d : x ≠ y) (n : ¬D.Arc x y) (r : ∀ i, link D i (e i)) :
    Chain.InnerPaths D.step x y k := by
  obtain ⟨L,g,h,w⟩ := (wiring e).unit_paths d (all_one e d)
  choose f a b using project_path e r
  rw [← g]
  refine Chain.inner_map d (fun j u => n ⟨j,u⟩) ((Chain.edge_family L w).mp h)
    f (fun p _ => a p) ?_
  intro p _ q _ m v i j
  by_contra! u
  exact m (has_port e p ⟨v,u⟩ (b p i)) (has_port e q ⟨v,u⟩ (b q j))

theorem from_hall (d : x ≠ y) (n : ¬D.Arc x y)
    (h : (∀ S : Finset (Port x y (Chain.kappa D.step x y)),
        S.card ≤ (S.biUnion (choices D)).card) →
      ∃ f : Equiv.Perm (Port x y (Chain.kappa D.step x y)), ∀ i, f i ∈ choices D i) :
    Chain.zeta D.step x y = Chain.kappa D.step x y := by
  obtain ⟨f,t⟩ := h (hall_hyp D d le_rfl)
  have a := to_paths f d n (fun i => by simpa [choices] using t i)
  obtain ⟨S,m,u⟩ := Chain.min_separator (R := D.step)
    (Chain.separator_exists d (fun j r => n ⟨j,r⟩))
  exact a.best fun _ p => (p.bound m.1).trans u.le

theorem vertex_menger (d : x ≠ y) (n : ¬D.Arc x y) :
    Chain.zeta D.step x y = Chain.kappa D.step x y :=
  from_hall d n (marriage (choices D) rfl).mpr

end
end Xu.DGraph.HallPath
