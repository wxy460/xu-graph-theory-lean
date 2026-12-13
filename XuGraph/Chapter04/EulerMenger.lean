import XuGraph.Chapter04.CoreCuts
import XuGraph.Chapter01.EulerCriteria

namespace Xu.DGraph
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (D : DGraph V E) [DecidableEq V]

theorem count_cores (x : V) (e : E) :
    (if D.tail e = x then 1 else 0) +
      (∑ S ∈ D.cores x, if D.Leaves (exclusive (D.cores x) S) e then 1 else 0) ≤
    (if D.head e = x then 1 else 0) +
      ∑ S ∈ D.cores x, if D.Enters S e then 1 else 0 := by
  have pay (a : D.head e ≠ x → ∃ S ∈ D.cores x, D.Enters S e) :
      1 ≤ (if D.head e = x then 1 else 0) +
      ∑ S ∈ D.cores x, if D.Enters S e then 1 else 0 := by
    by_cases j : D.head e = x
    · simp [j]
    obtain ⟨S,h,b⟩ := a j
    rw [if_neg j,zero_add]
    exact le_trans (le_of_eq (if_pos b).symm)
      (single_le_sum (f := fun T => if D.Enters T e then 1 else 0) (fun _ _ => Nat.zero_le _) h)
  by_cases i : D.tail e = x
  · rw [sum_eq_zero (fun S m => if_neg (show ¬ D.Leaves (exclusive (D.cores x) S) e from
      fun h => D.cores_miss m (i ▸ h.1.1))),add_zero,if_pos i]
    apply pay
    intro j
    obtain ⟨S,m,h⟩ := D.cores_cover j.symm
    exact ⟨S,m,fun b => D.cores_miss m (i ▸ b),h⟩
  rw [if_neg i,zero_add]
  by_cases z : ∃ S ∈ D.cores x, D.Leaves (exclusive (D.cores x) S) e
  · obtain ⟨S,u,h⟩ := z
    rw [sum_eq_single_of_mem S u,if_pos h]
    · apply pay
      intro j
      by_contra n
      refine h.2 ⟨?_,?_⟩
      · obtain ⟨T,t,g⟩ := D.cores_cover j.symm
        have a : D.tail e ∈ T := by_contra fun b => n ⟨T,t,b,g⟩
        exact (h.1.2 T t a).symm ▸ g
      intro T t g
      exact h.1.2 T t (by_contra fun b => n ⟨T,t,b,g⟩)
    exact fun T t ne => if_neg (fun a => ne (h.1.2 T t a.1.1).symm)
  rw [sum_eq_zero (fun S m => if_neg (fun h => z ⟨S,m,h⟩))]
  exact Nat.zero_le _

theorem core_sum (x : V) :
    D.outDegree x + (∑ S ∈ D.cores x, D.outSize (exclusive (D.cores x) S)) ≤
    D.inDegree x + (∑ S ∈ D.cores x, D.inSize S) := by
  unfold outDegree inDegree outSize inSize
  rw [sum_comm (s := D.cores x),sum_comm (s := D.cores x),
    ← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun e _ => D.count_cores x e

theorem balanced_of_eta (symm : ∀ a b, Chain.eta D.step a b = Chain.eta D.step b a) :
    D.Balanced := by
  have le (x : V) : D.outDegree x ≤ D.inDegree x := by
    have h := D.core_sum x
    have b : (∑ S ∈ D.cores x, D.inSize S) ≤
        ∑ S ∈ D.cores x, D.outSize (exclusive (D.cores x) S) :=
      sum_le_sum fun _ i => D.private_bound i symm
    omega
  exact fun x => (sum_eq_sum_iff_of_le (s := univ) (fun i _ => le i)).mp
    (D.degree_sums.1.trans D.degree_sums.2.symm) x (mem_univ _)

theorem eta_le_reverse (h : D.Balanced) (x y : V) :
    Chain.eta D.step x y ≤ Chain.eta D.step y x := by
  by_cases d : x = y
  · subst y; exact le_rfl
  rw [D.eta_iff (Ne.symm d), D.edge_menger d]
  intro S i j
  rw [(D.balanced_iff.mp h) S ⟨y,i⟩]
  exact D.local_le_in j i

theorem euler_eta_iff : D.Eulerian ↔
    D.Connected ∧ ∀ x y, Chain.eta D.step x y = Chain.eta D.step y x := by
  rw [D.euler_iff,and_congr_right_iff]
  exact fun _ => ⟨fun h x y => le_antisymm (D.eta_le_reverse h x y) (D.eta_le_reverse h y x),
    D.balanced_of_eta⟩

end Xu.DGraph
