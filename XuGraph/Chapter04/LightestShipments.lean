import XuGraph.Chapter04.PostalDecomposition
import XuGraph.Chapter02.DepthCycles

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) [Fintype E] [Fintype V]
    [DecidableEq V] [DecidableEq E] {n : E → ℕ} {w : E → ℝ}

def extraSupport (n : E → ℕ) := univ.filter fun e => 0 < n e

omit [Fintype V] in
theorem lightest_acyclic (pos : ∀ e, 0 < w e) (a : D.LightestCopies w n) :
    Chain.Acyclic (D.onEdges (extraSupport n)).step := by
  rintro ⟨_,x,p,c,rfl⟩
  obtain ⟨q,_,t⟩ := D.restrict_projection p
  have tr : q.edges.Nodup := by rw [t];exact List.Nodup.map Subtype.val_injective c.2.2
  have le (i) : q.edges.count i ≤ n i := by
    by_cases k : i ∈ q.edges
    · rw [List.count_eq_one_of_mem tr k]
      rw [t] at k
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp k
      exact (mem_filter.mp j.property).2
    rw [List.count_eq_zero.mpr k];exact Nat.zero_le _
  let m (i) := n i - q.edges.count i
  have eq (i) : (m i : ℝ) = (n i : ℝ) - ↑(q.edges.count i) := Nat.cast_sub (le i)
  have b : (D.postalCopies m).Balanced := by
    rw [D.balanced_copies_iff]
    intro v
    simp only [eq,D.divergence_sub,D.count_divergence,sub_self,sub_zero]
    exact (D.balanced_copies_iff n).mp a.1 v
  have l := a.2 m b
  refine (not_lt_of_ge l) (sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le _ _)) (pos i).le) ?_)
  have u : q.edges ≠ [] := by
    have k := c.1
    rw [Chain.length,← List.length_map (f := Subtype.val),← t] at k
    exact List.ne_nil_of_length_pos k
  obtain ⟨i,k⟩ := List.exists_mem_of_ne_nil _ u
  refine ⟨i,mem_univ _,mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ?_) (pos _)⟩
  unfold m
  exact Nat.sub_lt ((List.count_pos_iff.mpr k).trans_le (le i)) (List.count_pos_iff.mpr k)

theorem lightest_split (pos : ∀ e, 0 < w e) (a : D.LightestCopies w n) :
    ∃ L : List D.Shipment, L.length = D.postalDemand ∧ D.SplitsAs D.shortage D.surplus n L := by
  obtain ⟨f,r⟩ := (D.onEdges (extraSupport n)).topological_order (D.lightest_acyclic pos a)
  apply D.split_shipments _ _ _ (fun v => (f v).val) _ rfl D.demand_total.symm
    ((D.balanced_copies_iff n).mp a.1)
  exact fun e h => Nat.cast_lt.mpr (r _ _ ⟨⟨e,mem_filter.mpr ⟨mem_univ _,h⟩⟩,rfl⟩)

def MeetsDemand (L : List D.Shipment) :=
  (∀ v, (L.map Shipment.start).count v = D.shortage v) ∧
    ∀ v, (L.map Shipment.stop).count v = D.surplus v

noncomputable def shippingCost (w : E → ℝ) (L : List D.Shipment) :=
  (L.map fun a => a.path.pathWeight w).sum

omit [Fintype V] [DecidableEq V] in
theorem shipping_total (w : E → ℝ) (L : List D.Shipment) :
    D.shippingCost w L = ∑ i, ((D.cargo L).count i : ℝ) * w i := by
  have h : D.shippingCost w L = ((D.cargo L).map w).sum := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      simp only [shippingCost,cargo,List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,
        List.sum_append,Chain.pathWeight] at ih ⊢
      rw [ih]
  rw [h,Chain.count_weight]
  simp only [nsmul_eq_mul]

theorem cheapest_routes_iff (s : D.Strong) (pos : ∀ e, 0 < w e) (L : List D.Shipment)
    (h : D.MeetsDemand L) :
    D.LightestCopies w (fun i => (D.cargo L).count i) ↔
      ∀ K, D.MeetsDemand K → D.shippingCost w L ≤ D.shippingCost w K := by
  constructor
  · intro a K k
    rw [D.shipping_total,D.shipping_total]
    exact a.2 _ (D.copies_from_routes K k.1 k.2)
  intro a
  obtain ⟨f,i,o⟩ := D.integral_post w
  choose m eq using fun e => i.2 (.inl e)
  have b := D.copies_optimal s pos o m eq
  obtain ⟨K,_,l,r,d⟩ := D.lightest_split pos b
  have le := a K ⟨l,r⟩
  simp only [D.shipping_total,d] at le
  exact ⟨D.copies_from_routes L h.1 h.2,fun n t => le.trans (b.2 n t)⟩

end Xu.DGraph
