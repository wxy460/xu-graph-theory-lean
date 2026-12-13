import XuGraph.Chapter04.TileAssembly
import XuGraph.Chapter04.TileSeparation

namespace Xu.Sprague
open Tiling
noncomputable section

def base (S : List ℕ) : Set ℝ := {s | ∃ t ∈ S, s = (t : ℝ)}
def block (S : List ℕ) (k : ℕ) : Set ℝ := {s | ∃ t ∈ S, s = t * (W k : ℝ) / 3542}
def panel (A B : List ℕ) (n : ℕ) : Set ℝ :=
  base A ∪ {s | ∃ j < n, s ∈ block B j}

variable {s : ℝ} {i j n : ℕ} {A B : List ℕ}

theorem distinct_base (a : s ∈ base start) (b : s ∈ block sizes j) : False := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨v,k,e⟩ := b
  have z := (eq_div_iff (by norm_num : (3542 : ℝ) ≠ 0)).mp e
  exact no_initial_collision h k j (by exact_mod_cast z)

theorem distinct_blocks (a : s ∈ block sizes i) (b : s ∈ block sizes j) :
    i = j := by
  obtain ⟨u,h,rfl⟩ := a
  obtain ⟨v,k,e⟩ := b
  have z : u * W i = v * W j := by
    exact_mod_cast (div_left_inj' (by norm_num : (3542 : ℝ) ≠ 0)).mp e
  rcases lt_trichotomy i j with a|a|a
  · exact (no_collision h k a z).elim
  · exact a
  exact (no_collision k h a z.symm).elim

theorem bound_panel (a : s ∈ panel start sizes n) : s < H n := by
  rcases a with ⟨u,h,rfl⟩|⟨j,lt,t,h,rfl⟩
  · have p := (seeds.2.2.1 _ h).2
    have b : 300 < H n := by
      cases n with
      | zero => decide
      | succ n =>
        rw [H_succ]
        exact lt_of_lt_of_le (by decide : 300 < W 0) (growth.monotone (Nat.zero_le n))
    exact_mod_cast p.trans_lt b
  have a : W j ≤ H n := by
    cases n with
    | zero => omega
    | succ n => exact growth.monotone (Nat.le_of_lt_succ lt)
  have p : (t : ℝ) < 3542 := by
    exact_mod_cast lt_of_le_of_lt (seeds.2.2.2 _ h).2 (by decide : 1456 < 3542)
  have v : (0 : ℝ) < W j := Nat.cast_pos.mpr (W_pos j)
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr a)
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3542),mul_comm (W j : ℝ)]
  exact mul_lt_mul_of_pos_right p v

theorem block_sub (p : ∀ i ∈ B, i ∈ sizes) (j : ℕ) : block B j ⊆ block sizes j := by
  rintro _ ⟨t,m,rfl⟩
  exact ⟨t,p _ m,rfl⟩

theorem panel_sub (a : ∀ i ∈ A, i ∈ start) (p : ∀ i ∈ B, i ∈ sizes) (n : ℕ) :
    panel A B n ⊆ panel start sizes n := by
  rintro s (⟨t,m,rfl⟩|⟨j,h,w⟩)
  · exact Or.inl ⟨_,a _ m,rfl⟩
  exact Or.inr ⟨j,h,block_sub p _ w⟩

theorem panels_separate (n : ℕ) (s : ℝ) (a : s ∈ panel first left n) :
    s ∉ panel second right n := by
  have lf : ∀ i ∈ left, i ∈ sizes := fun _ h => List.mem_append_left _ h
  have rg : ∀ i ∈ right, i ∈ sizes := fun _ h => List.mem_append_right _ h
  rintro (⟨t,m,rfl⟩|⟨j,_,z⟩)
  · rcases a with ⟨u,b,e⟩|⟨i,_,w⟩
    · exact seeds.1 _ b ((Nat.cast_injective (R := ℝ) e) ▸ m)
    exact distinct_base ⟨_,List.mem_append_right _ m,rfl⟩ (block_sub lf _ w)
  rcases a with ⟨u,b,rfl⟩|⟨i,_,w⟩
  · exact distinct_base ⟨_,List.mem_append_left _ b,rfl⟩ (block_sub rg _ z)
  have e := distinct_blocks (block_sub lf i w) (block_sub rg j z)
  subst j
  obtain ⟨t,m,rfl⟩ := w
  obtain ⟨u,b,g⟩ := z
  have k : t * W i = u * W i := by
    exact_mod_cast (div_left_inj' (by norm_num : (3542 : ℝ) ≠ 0)).mp g
  have eq := Nat.eq_of_mul_eq_mul_right (W_pos i) k
  exact seeds.2.1 _ m (eq.symm ▸ b)

theorem assemble (a : ∀ i ∈ A, i ∈ start) (p : ∀ i ∈ B, i ∈ sizes)
    (t : Paved 820 504 (base A)) (q : ∀ j, Paved (W j) (W j) (block B j)) (n : ℕ) :
    Paved (W n) (H n) (panel A B n) := by
  induction n with
  | zero =>
    simp only [W_zero,H_zero,Nat.cast_ofNat]
    exact t.mono fun _ h => Or.inl h
  | succ n ih =>
    have f (s : ℝ) (h : s ∈ panel A B n) (b : s ∈ block B n) : False := by
      rcases panel_sub a p n h with m|⟨i,l,w⟩
      · exact distinct_base m (block_sub p n b)
      exact l.ne (distinct_blocks w (block_sub p n b))
    rw [H_succ,W_succ,Nat.cast_add,add_comm]
    apply (ih.flip.beside (q n) f).mono
    rintro s ((k|⟨j,l,w⟩)|w)
    · exact Or.inl k
    · exact Or.inr ⟨j,Nat.lt_succ_of_lt l,w⟩
    exact Or.inr ⟨n,Nat.lt_succ_self _,w⟩

theorem first_panel (n : ℕ) : Paved (W n) (H n) (panel first left n) := by
  apply assemble (fun _ h => List.mem_append_left _ h) (fun _ h => List.mem_append_left _ h)
  · rw [← SeedA.dimensions.2.1,← SeedA.dimensions.2.2]
    apply Paved.of_squared SeedA.perfect
    exact fun i => ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩
  intro j
  have x : 0 < (W j : ℝ) := Nat.cast_pos.mpr (W_pos _)
  have m := Paved.of_squared (A := Set.range fun i => ((SeedC.pieces i).s : ℝ))
    SeedC.perfect (fun i => ⟨i,rfl⟩)
  rw [SeedC.dimensions.2.1,SeedC.dimensions.2.2.1] at m
  have k := m.scale (show 0 < (W j : ℝ) / 154 by positivity)
  rw [div_mul_cancel₀ _ (by norm_num : (154 : ℝ) ≠ 0)] at k
  refine k.mono ?_
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_⟩
  push_cast
  ring

theorem second_panel (n : ℕ) : Paved (W n) (H n) (panel second right n) := by
  apply assemble (fun _ h => List.mem_append_right _ h) (fun _ h => List.mem_append_right _ h)
  · rw [← SeedB.dimensions.2.1,← SeedB.dimensions.2.2]
    apply Paved.of_squared SeedB.perfect
    exact fun i => ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,rfl⟩
  intro j
  have x : 0 < (W j : ℝ) := Nat.cast_pos.mpr (W_pos _)
  have m := Paved.of_squared (A := Set.range fun i => ((SeedD.pieces i).s : ℝ))
    SeedD.perfect (fun i => ⟨i,rfl⟩)
  rw [SeedD.dimensions.2.1,SeedD.dimensions.2.2.1] at m
  have k := m.scale (show 0 < (W j : ℝ) / 253 by positivity)
  rw [div_mul_cancel₀ _ (by norm_num : (253 : ℝ) ≠ 0)] at k
  refine k.mono ?_
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  refine ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_⟩
  push_cast
  ring

end
end Xu.Sprague
