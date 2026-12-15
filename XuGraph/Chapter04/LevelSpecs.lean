import XuGraph.Chapter04.LevelNumbers

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

def specs : ℕ → ℕ → ℕ → List (List Group)
  | 0,u,k => if u == 0 && k == 0 then [[]] else []
  | r+1,u,k =>
    if decide (3*u ≤ k ∧ k ≤ (r+3)*u) then
      (List.range (min u (k/(r+3)) + 1)).flatMap fun b =>
        (specs r (u-b) (k-b*(r+3))).map fun gs => seg (r+3) b ++ gs
    else []

def marks (m n : ℕ) : List (ℕ × ℕ × List Group) :=
  (List.range (n+1)).flatMap fun i =>
    (List.range (n+1)).flatMap fun j =>
      if decide (2 ≤ i ∧ 2 ≤ j ∧ i+j ≤ 2*m) then
        (specs (n-2) (n-1) (2*m-(i+j))).map fun gs => (i,j,gs)
      else []

def atMark (n : ℕ) (g : ℕ × ℕ × List Group) :=
  extend (n-1) g.1 g.2.1 g.2.2

def graphs (m n : ℕ) := (marks m n).flatMap (atMark n)

theorem cell_groups {r : ℕ} (V : Finset ℕ)
    (h : ∀ x ∈ V, 3 ≤ mass A W x ∧ mass A W x ≤ r+2) :
    ∃ gs, pool gs = V ∧ separate gs ∧ degrees A W gs ∧
      shape gs ∈ specs r #V (∑ x ∈ V, mass A W x) := by
  induction r generalizing V with
  | zero =>
    have e : V = ∅ := by
      by_contra p
      obtain ⟨x,q⟩ := nonempty_iff_ne_empty.mpr p
      have := h x q
      omega
    subst V
    exact ⟨[],rfl,trivial,by simp [degrees],by simp [shape,specs]⟩
  | succ r ih =>
    let U := V.filter fun x => mass A W x = r+3
    let T := V \ U
    have hu : U ⊆ V := filter_subset _ _
    have dis : Disjoint U T := disjoint_sdiff_self_left.symm
    have eq : U ∪ T = V := union_sdiff_of_subset hu
    have low (x) (v : x ∈ T) : 3 ≤ mass A W x ∧ mass A W x ≤ r+2 := by
      obtain ⟨p,q⟩ := mem_sdiff.mp v
      have neq : mass A W x ≠ r+3 := fun a => q (mem_filter.mpr ⟨p,a⟩)
      have := h x p
      omega
    obtain ⟨gs,e,s,a,m⟩ := ih T low
    have sum : ∑ x ∈ V, mass A W x = #U*(r+3) + ∑ x ∈ T, mass A W x := by
      rw [← eq,sum_union dis]
      congr 1
      exact (sum_congr (g := fun _ => r+3) rfl (fun x u => (mem_filter.mp u).2)).trans
        (by simp [U])
    have sz : #U+#T = #V := by rw [← card_union_of_disjoint dis,eq]
    refine ⟨block (r+3) U ++ gs,by rw [pool_append,pool_block,e,eq],
      add_block.mpr ⟨by rw [e];exact dis,s⟩,
      degrees_block.mpr ⟨fun _ u => (mem_filter.mp u).2,a⟩,?_⟩
    have bound : 3*#V ≤ ∑ x ∈ V, mass A W x ∧ ∑ x ∈ V, mass A W x ≤ (r+3)*#V := by
      constructor
      · simpa only [sum_const,smul_eq_mul,mul_comm #V] using
          sum_le_sum (s:=V) (fun x v => (h x v).1)
      simpa only [sum_const,smul_eq_mul,mul_comm #V] using
        sum_le_sum (s:=V) (fun x v => (h x v).2)
    rw [shape_append,shape_block,specs,if_pos (decide_eq_true bound)]
    have l := (Nat.le_div_iff_mul_le (show 0 < r+3 by omega)).mpr
      (show #U*(r+3) ≤ ∑ x ∈ V, mass A W x by rw [sum];omega)
    refine List.mem_flatMap.mpr ⟨#U,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨shape gs,?_,rfl⟩⟩
    · rw [show #V - #U = #T by omega,sum,Nat.add_sub_cancel_left]
      exact m

end Xu.Tiling.LevelSearch.Reduced
