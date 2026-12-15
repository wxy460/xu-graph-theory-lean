import XuGraph.Chapter01.MooreSmall
import XuGraph.Chapter01.GirthBounds

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

def firstRing (G : UGraph V E) (x : V) := Chain.layer (fun e a b => G.ends e = s(a,b)) x 1

theorem ring_link (x y : V) : (if y ∈ G.firstRing x then 1 else 0) ≤ G.adjMatrix x y := by
  split
  next h =>
    have t := Chain.layer_mem.mp h
    rw [Nat.cast_one] at t
    have n : y ≠ x := by rintro rfl; simp [Chain.distance_self] at t
    have a : G.Adj y x := (Chain.distance_one.mp t.le).resolve_left n
    exact (G.adj_pos x y).mpr (G.adj_symm a)
  exact Nat.zero_le _

theorem ring_bound (h : G.DegreeDiameter d k) (x : V) :
    G.order ≤ 1 + #(G.firstRing x) * ∑ i ∈ range k, (d-1)^i := by
  let R := fun e a b => G.ends e = s(a,b)
  have cap (v : V) : #(Chain.incoming R v) ≤ d := (G.incoming_bound v).trans h.1.le
  have each (i : ℕ) : #(Chain.layer R x (i+1)) ≤ #(G.firstRing x) * (d-1)^i := by
    induction i with
    | zero => rw [pow_zero,mul_one]; exact le_rfl
    | succ i ih =>
      rw [pow_succ,← mul_assoc]
      exact (Chain.grow_symmetric x i cap (fun _ _ _ a => a.trans (Sym2.eq_swap ..))).trans
        (Nat.mul_le_mul_right _ ih)
  have le := Chain.layer_cover (R := R) x h.2
  rw [sum_range_succ',Chain.layer_zero,add_comm] at le
  rw [mul_sum]
  exact le.trans (Nat.add_le_add_left (sum_le_sum fun i _ => each i) _)

theorem tight_row (h : G.DegreeDiameter d k)
    (large : 1+(d-1) * (∑ i ∈ range k, (d-1)^i) < G.order) (x : V) :
    G.degree x = d ∧ G.adjMatrix x x = 0 ∧ ∀ y, G.adjMatrix x y ≤ 1 := by
  let f (y : V) := if y ∈ G.firstRing x then (1:ℕ) else 0
  have t : ∑ y, f y = #(G.firstRing x) := by simp [f]
  have low (y) (_ : y ∈ (univ : Finset V)) : f y ≤ G.adjMatrix x y := ring_link x y
  have le := sum_le_sum low
  rw [t,adj_row] at le
  have cap : G.degree x ≤ d :=
    (show G.degree x ≤ G.maxDegree from le_sup' _ (mem_univ x)).trans h.1.le
  have ge : d ≤ #(G.firstRing x) := by
    by_contra! m
    exact (not_lt_of_ge ((ring_bound h x).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show #(G.firstRing x) ≤ d-1 by omega)) _))) large
  have eq := (sum_eq_sum_iff_of_le low).mp (show ∑ y, f y = ∑ y, G.adjMatrix x y by
    rw [t,adj_row];omega)
  refine ⟨by omega,?_,fun y => ?_⟩
  · rw [← eq x (mem_univ _)]
    simp [f,firstRing,Chain.layer_mem,Chain.distance_self]
  rw [← eq y (mem_univ _)]
  unfold f
  split <;> decide

theorem regular_of_tight (h : G.DegreeDiameter d k)
    (large : 1+(d-1) * (∑ i ∈ range k, (d-1)^i) < G.order) : G.Regular d :=
  fun x => (tight_row h large x).1

theorem bound_five_two : maximumOrder 5 2 ≤ 24 := by
  have lim := strict_moore_two 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases pos : (orders 5 2).Nonempty
  · obtain ⟨V,E,G,v,e,de,h,eq⟩ := maximum_mem pos
    by_contra! n
    have reg := regular_of_tight h (by
      rw [eq]
      exact lt_of_le_of_lt (b := 24) (by decide) n)
    obtain ⟨m,hm⟩ := G.odd_regular_even_order (by exact ⟨2,rfl⟩) reg
    omega
  simp [maximumOrder,Set.not_nonempty_iff_eq_empty.mp pos]

end UGraph

end
end Xu
