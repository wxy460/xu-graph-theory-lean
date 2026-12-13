import XuGraph.Chapter04.PostalCuts

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] (D : DGraph V E)
    {w : E → ℝ} {f : E ⊕ V ⊕ V → ℝ}

theorem rising_bound (u : V → ℕ) (g : E → ℝ) (nonneg : ∀ i, 0 ≤ g i)
    (b : ∀ v, D.divergence g v ≤ u v) (π : V → ℝ)
    (rise : ∀ i, 0 < g i → π (D.tail i) < π (D.head i)) (i : E) :
    g i ≤ ↑(∑ v, u v) := by
  rcases (nonneg i).eq_or_lt with z | a
  · rw [← z];exact Nat.cast_nonneg _
  let S := {v | π v ≤ π (D.tail i)}
  have m : D.Leaves S i := ⟨le_refl (π (D.tail i)),(rise i a).not_ge⟩
  have h : D.inWeight g S = 0 := by
    apply sum_eq_zero
    intro j _
    split
    next k =>
      exact (nonneg j).eq_or_lt.elim Eq.symm fun r =>
        (k.1 ((rise j r).le.trans k.2)).elim
    rfl
  have le : g i ≤ D.outWeight g S := by
    have all (j) (_ : j ∈ (univ : Finset E)) :
        0 ≤ if D.Leaves S j then g j else 0 := by split;exact nonneg j;exact le_rfl
    simpa only [if_pos m] using single_le_sum all (mem_univ i)
  rw [← sub_zero (D.outWeight g S),← h,← D.total_divergence] at le
  rw [Nat.cast_sum]
  exact le.trans ((sum_le_sum fun j _ => b j).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)))

theorem rising_post (pos : ∀ i, 0 < w i) (o : (D.postCosts w).Optimal f) :
    ∃ π : V → ℝ, ∀ i, 0 < f (.inl i) → π (D.tail i) < π (D.head i) := by
  obtain ⟨π,p⟩ := ((D.postCosts w).cheapest_iff_prices o.1.1).mp o.2
  refine ⟨π ∘ Sum.inl,fun i t => ?_⟩
  have e := ((D.postCosts w).prices_iff.mp p).2 (.inl i) t
  exact sub_pos.mp ((pos i).trans_le e)

theorem post_internal_bound (s : D.Strong) (pos : ∀ e, 0 < w e)
    (o : (D.postCosts w).Optimal f) (i) : f (.inl i) ≤ D.postalDemand := by
  obtain ⟨π,r⟩ := D.rising_post pos o
  apply D.rising_bound D.shortage (f ∘ Sum.inl) (fun j => (o.1.1.1 (.inl j)).1) _ π r
  intro v
  rw [D.post_divergence s o.1]
  exact sub_le_self _ (Nat.cast_nonneg _)

theorem post_unbounded (s : D.Strong) (pos : ∀ e, 0 < w e)
    (o : (D.postCosts w).Optimal f) :
    (D.postCosts w).BestUnbounded (internalArcs V E) f := by
  apply (D.postCosts w).optimal_unbounded _ o D.startPost
  · exact D.postal_ends.1.trans (D.postal_max s o.1).1.symm
  · rintro _ ⟨i,rfl⟩ a
    exact Sum.inl_ne_inr a.1
  rintro _ ⟨i,rfl⟩
  exact lt_of_le_of_lt (D.post_internal_bound s pos o i) (Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem copies_optimal (s : D.Strong) (pos : ∀ e, 0 < w e)
    (o : (D.postCosts w).Optimal f) (n : E → ℕ) (eq : ∀ i, f (.inl i) = n i) :
    D.LightestCopies w n := by
  constructor
  · rw [D.balanced_copies_iff,← show f ∘ Sum.inl = fun i => (n i : ℝ) from funext eq]
    exact D.post_divergence s o.1
  intro m b
  obtain ⟨a,t⟩ := D.flow_from_copies w b
  have k := ((D.post_unbounded s pos o).2 _ a).2 (t.trans (D.postal_max s o.1).1.symm)
  rw [D.post_cost,D.post_cost] at k
  simpa only [eq,extendPost,Sum.elim_inl] using k

theorem integral_post (w : E → ℝ) :
    ∃ f, D.postalNet.IntegralFlow f ∧ (D.postCosts w).Optimal f := by
  obtain ⟨g,_,i,m,_⟩ := D.postalNet.integral_max_flow D.postal_integral
  obtain ⟨f,_,j,o⟩ := (D.postCosts w).integral_correct D.postal_integral m i
  exact ⟨f,j,o⟩

variable [DecidableEq E]

theorem edmonds_johnson (s : D.Strong) (pos : ∀ e, 0 < w e) (r : V) :
    ∃ f, (D.postCosts w).BestUnbounded (internalArcs V E) f ∧ D.postalNet.IntegralFlow f ∧
      D.postalNet.value f = D.postalDemand ∧
      ∃ p : D.DirectedWalk r r, p.OptimalPost w ∧ (∀ e, f (.inl e) = p.repeats e) ∧
        p.pathWeight w = ∑ e, w e + (D.postCosts w).cost f := by
  obtain ⟨f,i,o⟩ := D.integral_post w
  choose n eq using fun e => i.2 (.inl e)
  have m := D.copies_optimal s pos o n eq
  have c : D.Connected := fun u v =>
    Relation.ReflTransGen.mono (r := D.Arc) (p := D.Adj) (fun _ _ a => Or.inl a) (s u v)
  obtain ⟨p,h,t⟩ := D.post_of_balanced c n m.1 r
  subst n
  refine ⟨f,D.post_unbounded s pos o,i,(D.postal_max s o.1).1,p,
    (D.duplicate_criterion c w p h).mpr m,eq,?_⟩
  simp only [p.weight_decomposition h,D.post_cost,eq]

omit [DecidableEq E] in
theorem postman_iff_strong (pos : ∀ e, 0 < w e) : Chain.Postman D.step w ↔ D.Strong := by
  classical
  constructor
  · rintro ⟨x,p,h⟩;exact D.post_strong ⟨x,p,h.1⟩
  intro h
  obtain ⟨x⟩ := D.vertices
  obtain ⟨_,_,_,_,p,a,_⟩ := D.edmonds_johnson h pos x
  exact ⟨x,p,a⟩

end Xu.DGraph
