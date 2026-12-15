import XuGraph.Chapter04.LevelFirst

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

def mass (A : Finset Arc) (W : Finset ℕ) (x : ℕ) := #(near A W x)

variable (h : Profile A m n 2)
include h

theorem no_loop (x : ℕ) : edge x x ∉ A := by
  intro l
  exact (lt_irrefl x) (by simpa [edge] using (h.ordered _ l).1)

theorem size_at (x : ℕ) : mass A (range (n+1)) x =
    #(A.filter (fun e => e.1 = x)) + #(A.filter (fun e => e.2 = x)) := by
  let a := A.filter fun e => e.1 = x
  let b := A.filter fun e => e.2 = x
  have split : near A (range (n+1)) x = a.image Prod.snd ∪ b.image Prod.fst := by
    ext y
    simp only [near,a,b,mem_filter,mem_range,mem_union,mem_image]
    constructor
    · rintro ⟨_,v⟩
      by_cases e : x ≤ y
      · rw [edge,min_eq_left e,max_eq_right e] at v
        exact .inl ⟨(x,y),⟨v,rfl⟩,rfl⟩
      rw [edge,min_eq_right (le_of_not_ge e),max_eq_left (le_of_not_ge e)] at v
      exact .inr ⟨(y,x),⟨v,rfl⟩,rfl⟩
    rintro (⟨⟨u,v⟩,⟨l,rfl⟩,rfl⟩|⟨⟨u,v⟩,⟨l,rfl⟩,rfl⟩)
    · obtain ⟨e,w⟩ := h.ordered _ l
      exact ⟨Nat.lt_succ_of_le w,by simpa only [edge,min_eq_left e.le,max_eq_right e.le] using l⟩
    obtain ⟨e,w⟩ := h.ordered _ l
    exact ⟨e.trans_le w |>.trans (by omega),by simpa only [edge,min_eq_right e.le,max_eq_left e.le] using l⟩
  have ia : Set.InjOn Prod.snd (↑a : Set Arc) :=
    fun _ u _ v e => Prod.ext ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm) e
  have ib : Set.InjOn Prod.fst (↑b : Set Arc) :=
    fun _ u _ v e => Prod.ext e ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm)
  have u : Disjoint (a.image Prod.snd) (b.image Prod.fst) := by
    apply disjoint_left.mpr
    intro i l q
    obtain ⟨j,s,rfl⟩ := mem_image.mp l
    obtain ⟨k,t,v⟩ := mem_image.mp q
    obtain ⟨s,a1⟩ := mem_filter.mp s
    obtain ⟨t,b1⟩ := mem_filter.mp t
    have := (h.ordered _ s).1
    have := (h.ordered _ t).1
    omega
  rw [mass,split,card_union_of_disjoint u,card_image_of_injOn ia,card_image_of_injOn ib]

theorem degree_sum : ∑ x ∈ range (n+1), mass A (range (n+1)) x = 2*m := by
  have value (f : Arc → ℕ) (e : ∀ a ∈ A, f a ≤ n) :
      ∑ x ∈ range (n+1), #(A.filter fun a => f a = x) = m := by
    simp_rw [card_filter]
    rw [sum_comm]
    trans ∑ _ ∈ A, 1
    · refine sum_congr rfl ?_
      intro a k
      have ha := e a k
      simp [ha]
    simpa using h.card
  simp_rw [size_at h]
  rw [sum_add_distrib,value Prod.fst (fun a k => (h.ordered _ k).1.le.trans (h.ordered _ k).2),
    value Prod.snd (fun a k => (h.ordered _ k).2),two_mul]

theorem middle (p : 0 < x) (q : x < n) : 3 ≤ mass A (range (n+1)) x := by
  have u := (h.internal x p q).2.2
  rw [size_at h,add_comm]
  exact u

theorem capacity (p : x ≤ n) : mass A (range (n+1)) x ≤ n := by
  have sub : near A (range (n+1)) x ⊆ (range (n+1)).erase x := by
    intro y a
    obtain ⟨w,g⟩ := mem_filter.mp a
    exact mem_erase.mpr ⟨fun eq => no_loop h x (eq ▸ g),w⟩
  have f := card_le_card sub
  rw [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le p)),card_range] at f
  exact f

end Xu.Tiling.LevelSearch.Reduced
