import XuGraph.Chapter04.TileAvoidance
import XuGraph.Chapter04.TilePanels
import Mathlib.Data.Real.Archimedean

namespace Xu.Sprague
open Tiling Set
noncomputable section

def pool (n : ℕ) : Set ℝ := panel start sizes n ∪ {(H n : ℝ), (W n : ℝ)}

theorem large (n : ℕ) : Paved (W (n+1)) (W (n+1)) (pool n) := by
  have a : panel first left n ⊆ panel start sizes n :=
    panel_sub (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h) n
  have b : panel second right n ⊆ panel start sizes n :=
    panel_sub (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h) n
  have h : (0 : ℝ) < H n := Nat.cast_pos.mpr (limits _).1
  have w : (0 : ℝ) < W n := Nat.cast_pos.mpr (W_pos _)
  have l : (H n : ℝ) < W n := Nat.cast_lt.mpr (limits n).2
  have u := (first_panel n).beside (Paved.square h) fun _ m => (bound_panel (a m)).ne
  have v := (Paved.square w).beside (second_panel n).flip
    (fun _ e m => ((bound_panel (b m)).trans l).ne e)
  have d : ∀ s ∈ panel first left n ∪ {(H n : ℝ)},
      s ∉ ({(W n : ℝ)} ∪ panel second right n) := by
    rintro s (m|m) (p|p)
    · exact ((bound_panel (a m)).trans l).ne p
    · exact panels_separate _ s m p
    · exact l.ne ((show s = (H n : ℝ) from m).symm.trans p)
    exact (bound_panel (b p)).ne m
  have p := u.above v d
  rw [add_comm (H n : ℝ) (W n)] at p
  rw [W_succ,Nat.cast_add]
  apply p.mono
  rintro s ((m|m)|(m|m))
  · exact Or.inl (a m)
  · exact Or.inr (Or.inl m)
  · exact Or.inr (Or.inr m)
  exact Or.inl (b m)

def multipliers : Set ℝ :=
  {1} ∪ (fun t : ℕ => (t : ℝ) / 820) '' {t | t ∈ start} ∪
  (fun t : ℕ => (t : ℝ) / 3542) '' {t | t ∈ sizes}

theorem finite_multipliers : multipliers.Finite :=
  ((finite_singleton _).union (start.finite_toSet.image _)).union (sizes.finite_toSet.image _)

theorem form {n : ℕ} (pos : 0 < n) {s : ℝ} (m : s ∈ pool n) :
    ∃ r ∈ multipliers, 0 < r ∧ r ≤ 1 ∧ ∃ j ≤ n, s = r * (W j : ℝ) := by
  rcases m with (⟨t,h,rfl⟩|⟨j,a,t,h,rfl⟩)|h
  · have v : 0 < (t : ℝ) := Nat.cast_pos.mpr (seeds.2.2.1 _ h).1
    refine ⟨_,.inl (.inr ⟨_,h,rfl⟩),by positivity,?_,0,Nat.zero_le _,?_⟩
    · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 820),one_mul]
      exact_mod_cast (seeds.2.2.1 _ h).2.trans (by decide : 300 ≤ 820)
    simp
  · have v : 0 < (t : ℝ) := Nat.cast_pos.mpr
      (lt_of_lt_of_le (by decide : 0 < 28) (seeds.2.2.2 _ h).1)
    refine ⟨_,.inr ⟨_,h,rfl⟩,by positivity,?_,j,a.le,by ring⟩
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3542),one_mul]
    exact_mod_cast (seeds.2.2.2 _ h).2.trans (by decide : 1456 ≤ 3542)
  refine ⟨1,.inl (.inl rfl),one_pos,le_rfl,?_⟩
  rcases h with a|a
  · cases n with
    | zero => omega
    | succ n => exact ⟨n,Nat.le_succ _,by rw [one_mul]; exact a⟩
  exact ⟨n,le_rfl,by rw [one_mul]; exact a⟩

def matchesAt (z r : ℝ) (k : ℕ) : Set ℕ :=
  {n | ∃ j, n = j + k ∧ z * (W (j+k+1) : ℝ) = r * (W j : ℝ)}

theorem unique_match {z : ℝ} (p : 0 < z) (r : ℝ) (k : ℕ) :
    (matchesAt z r k).Subsingleton := by
  rintro _ ⟨i,rfl,a⟩ _ ⟨j,rfl,b⟩
  have e : (W (i+k+1) : ℝ) * W j = (W (j+k+1) : ℝ) * W i := by
    apply mul_left_cancel₀ p.ne'
    rw [← mul_assoc,← mul_assoc,a,b,mul_right_comm]
  rw [ratio_unique k (i := i) (j := j) (by exact_mod_cast e)]

def bad (z : ℝ) : Set ℕ :=
  {n | 0 < n ∧ ∃ s ∈ pool n, (W (n+1) : ℝ)⁻¹ * s = z}

theorem finite_bad (z : ℝ) : (bad z).Finite := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/z)
  let U := ⋃ r ∈ multipliers, ⋃ k ∈ Iio K, matchesAt z r k
  by_cases p : 0 < z
  · have u : U.Finite := finite_multipliers.biUnion fun r _ =>
      (finite_Iio K).biUnion fun k _ => (unique_match p r k).finite
    refine u.subset ?_
    rintro n ⟨a,s,m,e⟩
    obtain ⟨r,b,_,v,j,c,rfl⟩ := form a m
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le c
    have t : 0 < (W (j+k+1) : ℝ) := Nat.cast_pos.mpr (W_pos _)
    have f : z * (W (j+k+1) : ℝ) = r * (W j : ℝ) := by
      rw [← e,mul_right_comm,inv_mul_cancel₀ t.ne',one_mul]
    have l : k < K := by
      by_contra! h
      have gt := (div_lt_iff₀ p).mp (hK.trans_le (Nat.cast_le.mpr h))
      have w : 0 < (W j : ℝ) := Nat.cast_pos.mpr (W_pos _)
      have g : (k : ℝ) * W j ≤ (W (j+k+1) : ℝ) := by
        exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans (gap j k)
      have eq := mul_le_mul_of_nonneg_left g p.le
      rw [f,← mul_assoc,mul_comm z] at eq
      exact (mul_lt_mul_of_pos_right (v.trans_lt gt) w).not_ge eq
    exact mem_biUnion b (mem_biUnion (show k ∈ Iio K from l) ⟨j,rfl,f⟩)
  apply Set.finite_empty.subset
  rintro n ⟨a,s,m,e⟩
  obtain ⟨r,_,v,_,j,_,rfl⟩ := form a m
  have w : 0 < (W j : ℝ) := Nat.cast_pos.mpr (W_pos _)
  have t : 0 < (W (n+1) : ℝ) := Nat.cast_pos.mpr (W_pos _)
  exact (p (e ▸ (show 0 < (W (n+1) : ℝ)⁻¹ * (r * (W j : ℝ)) by positivity))).elim

theorem avoid : Avoids 1 1 := by
  intro U u
  obtain ⟨N,b⟩ := (u.biUnion (t := bad) fun z _ => finite_bad z).bddAbove
  let n := N+1
  have h : 0 < (W (n+1) : ℝ) := Nat.cast_pos.mpr (W_pos _)
  have q := (large n).scale (inv_pos.mpr h)
  rw [inv_mul_cancel₀ h.ne'] at q
  refine q.mono ?_
  rintro _ ⟨s,m,rfl⟩ t
  exact (Nat.lt_succ_self N).not_ge (b (mem_biUnion t ⟨Nat.succ_pos _,s,m,rfl⟩))

theorem sprague {w h : ℝ} (wp : 0 < w) (hp : 0 < h) :
    PerfectSize w h ↔ ∃ q : ℚ, w/h = (q : ℝ) :=
  avoid.sprague wp hp

end
end Xu.Sprague
