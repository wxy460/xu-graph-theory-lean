import XuGraph.Chapter04.LevelBudget

namespace Xu.Tiling
open Finset
namespace LevelSearch
variable {m n i : ℕ} {A : Finset Arc}

variable {r : ℕ}

def allowed (m n r i : ℕ) (t b : List Arc) : Bool :=
  let l := (t.filter (fun e => e.2 == i)).length
  let d := (t.filter (fun e => decide (e.2 ≤ i))).length
  decide (((i = 0 ∧ r ≤ b.length) ∨
      (0 < i ∧ 0 < l ∧ 0 < b.length ∧ 3 ≤ l + b.length)) ∧
    (t.length + b.length + d + 3 * (n - (i+1)) + r ≤ 2*m))

def build (m n r : ℕ) : ℕ → List (List Arc)
  | 0 => [[]]
  | i+1 => (build m n r i).flatMap fun t =>
      ((row n i).sublists.filter (allowed m n r i t)).map (t ++ ·)

def search (m n r : ℕ) :=
  (build m n r n).filter fun t =>
    t.length == m && decide (r ≤ (t.filter fun e => e.2 == n).length)

theorem Profile.prefix_found (h : Profile A m n r) (i : ℕ) (k : i ≤ n) :
    ∃ t ∈ build m n r i, t.Nodup ∧ t.toFinset = A.filter fun e => e.1 < i := by
  induction i with
  | zero => exact ⟨[],by simp [build],by simp,by simp⟩
  | succ i ih =>
    obtain ⟨t,m,l,f⟩ := ih (by omega)
    let b := (row n i).filter (fun e => e ∈ A)
    have g : b.toFinset = A.filter (fun e => e.1 = i) := by
      ext e
      simp only [b,List.mem_toFinset,List.mem_filter,row_mem,decide_eq_true_eq,mem_filter]
      exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,h.ordered e a.1⟩,a.1⟩⟩
    have j : b.Nodup := (row_nodup n i).filter _
    have d : (t ++ b).Nodup := by
      refine List.nodup_append.mpr ⟨l,j,?_⟩
      rintro e w _ u rfl
      rw [← List.mem_toFinset,f,mem_filter] at w
      rw [← List.mem_toFinset,g,mem_filter] at u
      exact w.2.ne u.2
    have pr : (t ++ b).toFinset = A.filter (fun e => e.1 < i+1) := by
      rw [List.toFinset_append,f,g]
      ext e
      simp only [mem_union,mem_filter]
      grind
    have one : (t.filter fun e => e.2 == i).toFinset = A.filter (fun e => e.2 = i) := by
      ext e
      simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq,mem_filter]
      rw [← List.mem_toFinset,f,mem_filter]
      exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a =>
        ⟨⟨a.1,(h.ordered e a.1).1.trans_eq a.2⟩,a.2⟩⟩
    have earlier : (t.filter fun e => decide (e.2 ≤ i)).toFinset =
        A.filter (fun e => e.2 < i+1) := by
      ext e
      simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_filter]
      rw [← List.mem_toFinset,f,mem_filter]
      exact ⟨fun q => ⟨q.1.1,Nat.lt_succ_of_le q.2⟩,fun q =>
        ⟨⟨q.1,(h.ordered e q.1).1.trans_le (Nat.le_of_lt_succ q.2)⟩,Nat.le_of_lt_succ q.2⟩⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨List.mem_sublists.mpr List.filter_sublist,?_⟩,rfl⟩⟩,d,pr⟩
    rw [allowed,decide_eq_true_eq]
    constructor
    · rw [← List.toFinset_card_of_nodup j,g,← List.toFinset_card_of_nodup (l.filter _),one]
      rcases Nat.eq_zero_or_pos i with z|z
      · exact .inl ⟨z,z ▸ h.start⟩
      exact .inr ⟨z,h.internal i z k⟩
    rw [← List.length_append,← List.toFinset_card_of_nodup d,pr,
      ← List.toFinset_card_of_nodup (l.filter _),earlier]
    exact h.budget (Nat.succ_pos _) k

theorem Profile.found (h : Profile A m n r) : ∃ t ∈ search m n r, t.Nodup ∧ t.toFinset = A := by
  obtain ⟨t,l,d,u⟩ := h.prefix_found n le_rfl
  have v := u.trans (filter_true_of_mem fun e i => (h.ordered e i).1.trans_le (h.ordered e i).2)
  refine ⟨t,List.mem_filter.mpr ⟨l,?_⟩,d,v⟩
  have f : (t.filter fun e => e.2 == n).toFinset = A.filter (fun e => e.2 = n) := by
    rw [← v]
    ext
    simp
  rw [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,← List.toFinset_card_of_nodup d,v,
    ← List.toFinset_card_of_nodup (d.filter _),f]
  exact ⟨h.card,h.finish⟩

end LevelSearch

end Xu.Tiling
