import XuGraph.Chapter04.PostalPieces

namespace Xu.DGraph
open Finset
variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (D : DGraph V E)

theorem split_shipments (a b : V → ℕ) (n : E → ℕ) (π : V → ℝ) (k : ℕ)
    (sa : ∑ v, a v = k) (sb : ∑ v, b v = k)
    (h : ∀ v, D.divergence (fun i => (n i : ℝ)) v = ↑(a v) - (b v : ℝ))
    (rise : ∀ i, 0 < n i → π (D.tail i) < π (D.head i)) :
    ∃ L : List D.Shipment, L.length = k ∧ D.SplitsAs a b n L := by
  induction k generalizing a b n with
  | zero =>
    have z (i) : n i = 0 := by
      have le := D.rising_bound a (fun i => (n i : ℝ)) (fun _ => Nat.cast_nonneg _)
        (fun v => (h v).trans_le (sub_le_self _ (Nat.cast_nonneg _))) π
        (fun j p => rise j (Nat.cast_pos.mp p)) i
      rw [sa] at le
      exact Nat.eq_zero_of_le_zero (Nat.cast_le.mp le)
    have t (u : V → ℕ) (e : ∑ v, u v = 0) (v) : u v = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp e v (mem_univ _)
    exact ⟨[],rfl,by simp [SplitsAs,cargo,t a sa,t b sb,z]⟩
  | succ k ih =>
    obtain ⟨x,_,e⟩ := (sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (sa.symm ▸ Nat.succ_pos k : 0 < ∑ v, a v)
    obtain ⟨y,t,p,u,m⟩ := D.shipment_path a b n e h
    have le (i) : p.edges.count i ≤ n i := by
      by_cases r : i ∈ p.edges
      · rw [List.count_eq_one_of_mem (p.simple_path D.compatible u).1 r]
        exact m _ r
      rw [List.count_eq_zero.mpr r]
      exact Nat.zero_le _
    have dec (c : V → ℕ) (sc : ∑ v, c v = k + 1) (z : V) (pos : 0 < c z) :
        (∑ v, (c v - if z = v then 1 else 0)) = k := by
      have eq (v) : (c v - if z = v then 1 else 0) + (if z = v then 1 else 0) = c v :=
        Nat.sub_add_cancel (by split;subst v;exact pos;exact Nat.zero_le _)
      have f := sum_congr (s₁ := univ) rfl fun v _ => eq v
      rw [sum_add_distrib,Fintype.sum_ite_eq,sc] at f
      exact Nat.add_right_cancel f
    obtain ⟨L,j,r,s,d⟩ := ih _ _ (fun i => n i - p.edges.count i)
      (dec a sa x e) (dec b sb y t) (D.remove_shipment a b n e t h p le)
      (fun i u => rise i (Nat.zero_lt_of_lt (Nat.lt_of_sub_pos u)))
    refine ⟨⟨x,y,p,u⟩ :: L,by simp [j],fun v => ?_,fun v => ?_,fun i => ?_⟩
    · simp only [List.map_cons,List.count_cons,beq_iff_eq,r]
      rw [Nat.sub_add_cancel (by split;subst v;exact e;exact Nat.zero_le _)]
    · simp only [List.map_cons,List.count_cons,beq_iff_eq,s]
      rw [Nat.sub_add_cancel (by split;subst v;exact t;exact Nat.zero_le _)]
    change (p.edges ++ D.cargo L).count i = _
    rw [List.count_append,d,Nat.add_sub_of_le (le _)]

omit [Fintype V] in
theorem cargo_divergence (L : List D.Shipment) (v : V) :
    D.divergence (fun i => ↑((D.cargo L).count i)) v =
      ↑((L.map Shipment.start).count v) - (↑((L.map Shipment.stop).count v) : ℝ) := by
  induction L with
  | nil => simp [divergence,cargo]
  | cons p L ih =>
    have h (i) : ((D.cargo (p :: L)).count i : ℝ) =
        ↑(p.path.edges.count i) + (↑((D.cargo L).count i) : ℝ) := by
      simp [cargo]
    have add (a b : E → ℝ) :
        D.divergence (fun i => a i + b i) v = D.divergence a v + D.divergence b v := by
      unfold divergence
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      split_ifs <;> ring
    simp only [h,add,D.count_divergence,ih,List.map_cons,List.count_cons,beq_iff_eq,Nat.cast_add,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    ring

omit [Fintype V] in
theorem copies_from_routes (L : List D.Shipment)
    (l : ∀ v, (L.map Shipment.start).count v = D.shortage v)
    (r : ∀ v, (L.map Shipment.stop).count v = D.surplus v) :
    (D.postalCopies fun e => (D.cargo L).count e).Balanced := by
  rw [D.balanced_copies_iff]
  intro v
  rw [D.cargo_divergence,l,r]

theorem optimal_split (s : D.Strong) {w : E → ℝ} (pos : ∀ e, 0 < w e)
    {f : E ⊕ V ⊕ V → ℝ} (o : (D.postCosts w).Optimal f)
    (n : E → ℕ) (eq : ∀ i, f (.inl i) = n i) :
    ∃ L : List D.Shipment, L.length = D.postalDemand ∧
      D.SplitsAs D.shortage D.surplus n L := by
  obtain ⟨π,r⟩ := D.rising_post pos o
  apply D.split_shipments _ _ _ π _ rfl D.demand_total.symm
  · exact (D.balanced_copies_iff _).mp (D.copies_optimal s pos o n eq).1
  exact fun i t => r _ (by rw [eq];exact Nat.cast_pos.mpr t)

end Xu.DGraph
