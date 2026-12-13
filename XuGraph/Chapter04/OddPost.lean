import XuGraph.Chapter04.GuanCriterion
import XuGraph.Chapter02.CutSize
import XuGraph.Chapter01.EulerEndpoints

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) {x y r : V} [DecidableEq V] [DecidableEq E]
    [Fintype E] [Fintype V]

omit [DecidableEq E] in
theorem odd_pair_reaches (a : G.EndParity x y) : G.related.r x y := by
  classical
  apply (G.reach_iff_cut _ _).mpr
  intro S mx my
  by_contra k
  have z : G.cutFin S = ∅ := eq_empty_of_forall_notMem fun i t => k ⟨i,G.mem_cutFin.mp t⟩
  have t := G.cut_degree_sum S.toFinset
  rw [Set.coe_toFinset,z,card_empty,zero_add] at t
  have b : Even (∑ i ∈ S.toFinset, G.degree i) := by rw [t];exact even_two_mul _
  have eq : S.toFinset.filter (fun i => Odd (G.degree i)) = {x} := by
    ext i
    rw [mem_filter,Set.mem_toFinset,mem_singleton,← Nat.not_even_iff_odd,a]
    constructor
    · rintro ⟨m,n⟩
      by_contra ne
      exact n (iff_of_false (Ne.symm ne) (fun e => my (e.symm ▸ m)))
    rintro rfl
    exact ⟨mx,fun v => my ((v.mp rfl).symm ▸ mx)⟩
  rw [even_sum_iff_even_card_odd,eq,card_singleton] at b
  exact (by decide : ¬Even 1) b

omit [Fintype V] in
theorem extra_parity (a : G.EndParity x y) {H : Finset E} (h : G.EvenOn Hᶜ) :
    (G.onEdges H).EndParity x y := by
  intro v
  have eq : G.degreeOn H v = (G.onEdges H).degree v :=
    sum_subtype H (p := (· ∈ H)) (fun _ => Iff.rfl) (fun i => multiplicity v (G.ends i))
  have m : G.degreeOn H v + G.degreeOn Hᶜ v = G.degree v := sum_add_sum_compl _ _
  rw [eq] at m
  have b := a v
  rwa [← m,Nat.even_add,iff_true_intro (h v),iff_true] at b

theorem odd_path_in_repeats (a : G.EndParity x y) {H : Finset E} (h : G.EvenOn Hᶜ) :
    ∃ p : G.Walk x y, p.Path ∧ ∀ i ∈ p.edges, i ∈ H := by
  have r := (G.onEdges H).odd_pair_reaches (G.extra_parity a h)
  obtain ⟨p,b⟩ := ((G.onEdges H).path_iff_reach x y).mpr r
  obtain ⟨q,d,m⟩ := G.restore_edges p
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · rw [Chain.Trail,m]
    exact b.1.map Subtype.val_injective
  · rw [Chain.interior,d];exact b.2
  intro i hi
  rw [m,List.mem_map] at hi
  obtain ⟨j,_,rfl⟩ := hi
  exact j.property

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem postal_price (w : E → ℝ) (π : V → ℝ)
    (edge : ∀ i u v, G.ends i = s(u,v) → π v - π u ≤ w i) (p : G.Walk x y) :
    π y - π x ≤ p.pathWeight w := by
  induction p with
  | nil => simp [Chain.pathWeight,Chain.edges]
  | @cons u v _ e a p ih =>
    rw [Chain.weight_cons]
    linarith [edge e u v a]

theorem postal_price_bound (a : G.EndParity x y) (w : E → ℝ) (pos : ∀ i, 0 < w i)
    (π : V → ℝ) (edge : ∀ i u v, G.ends i = s(u,v) → π v - π u ≤ w i)
    (p : G.Walk r r) (h : p.Postal) :
    (∑ i, w i) + (π y - π x) ≤ p.pathWeight w := by
  rw [p.weight_decomposition h]
  apply add_le_add_right
  obtain ⟨q,b,t⟩ := G.odd_path_in_repeats a (G.post_even p h)
  refine (G.postal_price w π edge q).trans (le_trans ?_ (odds_cost w pos _).1)
  rw [Chain.pathWeight,← List.sum_toFinset w b.1]
  exact sum_le_sum_of_subset_of_nonneg (fun i m => t i (List.mem_toFinset.mp m))
    (fun i _ _ => (pos i).le)

theorem absolute_postal_bound (a : G.EndParity x y) (w : E → ℝ) (pos : ∀ i, 0 < w i)
    (π : V → ℝ) (edge : ∀ i u v, G.ends i = s(u,v) → |π v - π u| ≤ w i)
    (p : G.Walk r r) (h : p.Postal) :
    (∑ i, w i) + |π y - π x| ≤ p.pathWeight w := by
  have le := fun i u v e => (le_abs_self _).trans (edge i u v e)
  have b : G.EndParity y x := fun v => (a v).trans (iff_comm)
  rcases le_total (π x) (π y) with t|t
  · rw [abs_of_nonneg (sub_nonneg.mpr t)]
    exact G.postal_price_bound a w pos π le p h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr t)]
  exact G.postal_price_bound b w pos π le p h

end Xu.UGraph
