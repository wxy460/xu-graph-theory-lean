import XuGraph.Chapter04.ThirteenSets
import XuGraph.Chapter04.LevelMatch

namespace Xu.Tiling.Thirteen
open LevelSearch

variable {a b : Bands} {w h u v : ℕ}

theorem ratio_div (g : w*v = h*u) (p : 0 < h) (q : 0 < v) :
    w*131071/h = u*131071/v := by
  rw [← Nat.mul_div_mul_right (w*131071) h q, ← Nat.mul_div_mul_right (u*131071) v p]
  rw [Nat.mul_comm v h,Nat.mul_right_comm w,Nat.mul_right_comm u,g,Nat.mul_comm h u]

theorem same_bucket (p : 0 < a.width ∧ 0 < a.height) (q : 0 < b.width ∧ 0 < b.height)
    (r : compatible a b) : bucket a = bucket b := by
  have h := beq_iff_eq.mp (Bool.and_eq_true_iff.mp r).1
  have d : a.width.toNat * b.width.toNat = a.height.toNat * b.height.toNat := by
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_mul,Nat.cast_mul,Int.toNat_of_nonneg p.1.le,Int.toNat_of_nonneg q.1.le,
      Int.toNat_of_nonneg p.2.le,Int.toNat_of_nonneg q.2.le,h]
  unfold bucket key
  rw [ratio_div d (by omega) (by omega),ratio_div d.symm (by omega) (by omega),Nat.add_comm]

theorem kept_mem (h : kept a) : a ∈ candidates := by
  have s := List.contains_iff_mem.mp h
  unfold candidates
  rw [List.mem_flatten]
  cases p : bins[bucket a]? with
  | none =>
    rw [p] at s
    contradiction
  | some l =>
    rw [p] at s
    exact ⟨l,List.mem_of_getElem? p,s⟩

theorem bucket_lt (a : Bands) : bucket a < 128 :=
  Nat.mod_lt _ (by decide)

theorem positive : bins.all (fun l => l.all fun x => decide (0 < x.width ∧ 0 < x.height)) := by
  decide +kernel

theorem kept_positive (s : kept a) : 0 < a.width ∧ 0 < a.height := by
  obtain ⟨l,u,p⟩ := List.mem_flatten.mp (kept_mem s)
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp positive l u) a p)

theorem non_square : bins.all (fun l => l.all fun x => x.width != x.height) := by
  decide +kernel

theorem kept_unequal (s : kept a) : a.width ≠ a.height := by
  obtain ⟨l,u,p⟩ := List.mem_flatten.mp (kept_mem s)
  exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp non_square l u) a p)

def pool (i : ℕ) : List Bands := bins[i]?.getD []

theorem both (p : kept a) (q : kept b) (c : compatible a b) :
    ∃ i < 128, a ∈ pool i ∧ b ∈ pool i := by
  refine ⟨bucket a,bucket_lt _,List.contains_iff_mem.mp p,?_⟩
  rw [same_bucket (kept_positive p) (kept_positive q) c]
  exact List.contains_iff_mem.mp q

end Xu.Tiling.Thirteen
