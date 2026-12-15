import XuGraph.Chapter04.LevelSearch

namespace Xu.Tiling
open Finset
namespace LevelSearch
variable {m n i : ℕ} {A : Finset Arc}

variable {r : ℕ}

structure Profile (A : Finset Arc) (m n r : ℕ) : Prop extends Plausible n A m where
  card : A.card = m
  start : r ≤ (A.filter fun a => a.1 = 0).card
  finish : r ≤ (A.filter fun a => a.2 = n).card

def spent (A : Finset Arc) (i : ℕ) :=
  (A.filter fun a => a.1 < i).card + (A.filter fun a => a.2 < i).card

theorem step_count (A : Finset Arc) (f : Arc → ℕ) (i : ℕ) :
    (A.filter fun a => f a < i+1).card =
      (A.filter fun a => f a < i).card + (A.filter fun a => f a = i).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext a
    simp only [mem_filter,mem_union]
    grind
  exact disjoint_left.mpr fun v l u => (mem_filter.mp l).2.ne (mem_filter.mp u).2

theorem Profile.budget (h : Profile A m n r) (p : 0 < i) (b : i ≤ n) :
    spent A i + 3*(n-i) + r ≤ 2*m := by
  induction b using Nat.decreasingInduction with
  | self =>
    have l := (card_filter_le A (fun a => a.1 < n)).trans h.bound
    have t := step_count A Prod.snd n
    have k := (card_filter_le A (fun a => a.2 < n+1)).trans h.bound
    have z := h.finish
    unfold spent
    omega
  | of_succ j hj ih =>
    have w := (h.internal j p hj).2.2
    have g := ih (by omega)
    unfold spent at *
    rw [step_count,step_count] at g
    omega

theorem Profile.bound_levels (h : Profile A m n r) (p : 0 < n) :
    3 * (n-1) + 2*r ≤ 2*m := by
  have k := h.budget Nat.zero_lt_one p
  unfold spent at k
  rw [step_count] at k
  have s := h.start
  omega

end LevelSearch

end Xu.Tiling
