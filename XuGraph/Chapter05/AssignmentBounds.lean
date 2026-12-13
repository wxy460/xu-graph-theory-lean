import XuGraph.Chapter05.WeightedBoard

namespace Xu.Assignment
open Finset
variable {W : Type*} {n : ℕ} {M N : Finset (Edge n)} {w : Board n W} {u : Label n W}
  [NeZero n] [AddCommGroup W] [LinearOrder W] [IsOrderedAddMonoid W]

omit [IsOrderedAddMonoid W] in
theorem trivial_feasible (w : Board n W) : Feasible w (trivial w) := by
  intro i j
  simp only [trivial,add_zero]
  exact le_sup' _ (mem_univ _)

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem Perfect.sum (h : Perfect M) (u : Label n W) :
    ∑ e ∈ M, (u.x e.1 + u.y e.2) = total u := by
  obtain ⟨p,g,rfl⟩ := h.rep
  rw [diagonal,sum_image (fun _ _ _ _ h => congrArg Prod.fst h),sum_add_distrib]
  exact congrArg ((∑ i, u.x i) + ·) (Equiv.sum_comp (Equiv.ofBijective p g) u.y)

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem tight_sum (h : Perfect M) (c : ∀ e ∈ M, Tight w u e) :
    weight w M = total u := by
  exact (sum_congr rfl (fun e m => (c e m).symm)).trans (h.sum u)

theorem bound (h : Perfect M) (f : Feasible w u) : weight w M ≤ total u :=
  (sum_le_sum fun e _ => f e.1 e.2).trans_eq (h.sum u)

theorem maximum (h : Perfect M) (f : Feasible w u) (c : ∀ e ∈ M, Tight w u e) :
    MaxWeight w M := ⟨h,fun _ d => (bound d f).trans_eq (tight_sum h c).symm⟩

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem transform_weight (a : W) (w : Board n W) (h : Perfect M) :
    weight (transform a w) M = n • a - weight w M := by
  simp only [weight,transform,sum_sub_distrib,sum_const,(perfect_iff.mp h).2]

theorem conversion (a : W) : MaxWeight (transform a w) M ↔ MinWeight w M := by
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,fun N t => ?_⟩
    simpa only [transform_weight a w t,transform_weight a w h,sub_le_sub_iff_left] using g N t
  rintro ⟨h,g⟩
  exact ⟨h,fun N t => by rw [transform_weight a w t,transform_weight a w h];exact sub_le_sub_left (g N t) _⟩

theorem extremes {a : W} (m : MaxWeight (transform a w) M) (t : MinWeight w N) :
    weight (transform a w) M = n • a - weight w N := by
  have g := (conversion a).mp m
  rw [transform_weight a w m.1,le_antisymm (g.2 _ t.1) (t.2 _ m.1)]

theorem optimal_tight (h : Perfect M) (f : Feasible w u) (c : ∀ e ∈ M, Tight w u e)
    (t : Perfect N) : MaxWeight w N ↔ ∀ e ∈ N, Tight w u e := by
  refine ⟨fun b e i => ?_,maximum t f⟩
  have r : total u ≤ weight w N := (tight_sum h c).symm.trans_le (b.2 _ h)
  by_contra q
  have d : weight w N < total u := by
    rw [← t.sum]
    exact sum_lt_sum (fun a _ => f a.1 a.2) ⟨e,i,lt_of_le_of_ne (f _ _) (Ne.symm q)⟩
  exact d.not_ge r

end Xu.Assignment
