import XuGraph.Chapter07.BoxRectangle

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes
variable {A B S : Finset (V × W)} {T : Finset V} {U : Finset W}

theorem short_count [Fintype V] [DecidableEq V] (p : V → ℕ) (R : Finset V)
    (h : ∑ x, p x < Fintype.card V * k) (l : ∀ x ∈ R, m ≤ p x) (b : ∀ x ∉ R, k ≤ p x) :
    1 ≤ R.card ∧ Fintype.card V * (m+1) ≤ (∑ x, p x) + R.card := by
  obtain ⟨x,t⟩ : ∃ x, p x < k := by
    by_contra! f
    exact h.not_ge (by simpa using card_nsmul_le_sum univ p k (fun a _ => f a))
  have i : x ∈ R := Classical.byContradiction fun r => t.not_ge (b x r)
  have j : m < k := lt_of_le_of_lt (l x i) t
  have s := card_nsmul_le_sum univ (fun x => p x + if x ∈ R then 1 else 0) (m+1) (by
    intro y _
    by_cases e : y ∈ R
    · simpa [e] using l y e
    simpa [e] using (j.trans_le (b y e) : m+1 ≤ p y))
  refine ⟨card_pos.mpr ⟨_,i⟩,?_⟩
  simpa [sum_add_distrib,← card_filter] using s

theorem crossed_size {f g a b : ℕ} (c : 1 ≤ a) (d : 1 ≤ b) (i : 1 ≤ f) (j : 1 ≤ g)
    (r : a * (g+1) ≤ k+f) (s : b * (f+1) ≤ k+g) : a + b ≤ k + 1 := by
  have t := Nat.mul_le_mul_left (a-1) j
  have u := Nat.mul_le_mul_left (b-1) i
  rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at t u
  have z : g ≤ a*g := Nat.le_mul_of_pos_left _ c
  have w : f ≤ b*f := Nat.le_mul_of_pos_left _ d
  rw [Nat.mul_add,Nat.mul_one] at r s
  omega

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

theorem empty_rows (g : Chain.Gap (D.cartesian J).step A B)
    (a : ∀ x, x ∈ atFirst A)
    (l : ((A ∪ B)ᶜ).card < Fintype.card V * J.vertexConnectivity) :
    1 ≤ ((atFirst B)ᶜ).card ∧
    Fintype.card V * (((atFirst (flip A))ᶜ).card+1) ≤ ((A ∪ B)ᶜ).card + ((atFirst B)ᶜ).card := by
  let R := (atFirst B)ᶜ
  let C := (atFirst (flip A))ᶜ
  have p (x : V) (i : x ∈ R) : C.card ≤ (row (A ∪ B)ᶜ x).card := by
    apply card_le_card
    intro u h
    exact mem_row.mpr (mem_compl.mpr fun j => (mem_union.mp j).elim
      (fun t => mem_compl.mp h (second_mem t)) (fun t => mem_compl.mp i (first_mem t)))
  have q (x : V) (i : x ∉ R) : J.vertexConnectivity ≤ (row (A ∪ B)ᶜ x).card :=
    slice_min g (a x) (not_not.mp (i ∘ mem_compl.mpr))
  have t := short_count (fun x => (row (A ∪ B)ᶜ x).card) R (by rw [sum_rows];exact l) p q
  rw [sum_rows] at t
  exact t

theorem crossed (g : Chain.Gap (D.cartesian J).step A B)
    (a : ∀ x, x ∈ atFirst A) (b : ∀ u, u ∈ atFirst (flip B))
    (l : ((A ∪ B)ᶜ).card < Fintype.card V * J.vertexConnectivity)
    (r : ((A ∪ B)ᶜ).card < Fintype.card W * D.vertexConnectivity) :
    Fintype.card V + Fintype.card W ≤ ((A ∪ B)ᶜ).card + 1 := by
  obtain ⟨i,j⟩ := empty_rows g a l
  have t := empty_rows (flip_gap (reverse_gap g)) b
  rw [flip_union,card_flip,union_comm B A,DGraph.reverse_vertex,flip_flip] at t
  haveI := D.vertices
  haveI := J.vertices
  exact crossed_size Fintype.card_pos Fintype.card_pos i (t r).1 j (t r).2

theorem same_rows (g : Chain.Gap (D.cartesian J).step A B)
    (a : ∀ x, x ∈ atFirst A) (b : ∀ x, x ∈ atFirst B) :
    Fintype.card V * J.vertexConnectivity ≤ ((A ∪ B)ᶜ).card := by
  have t := card_nsmul_le_sum univ (fun x => (row (A ∪ B)ᶜ x).card) J.vertexConnectivity
    (fun x _ => slice_min g (a x) (b x))
  simpa only [card_univ,smul_eq_mul,sum_rows] using t

end Boxes

end
end Xu
