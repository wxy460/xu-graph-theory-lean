import XuGraph.Chapter04.LevelSpecs

namespace Xu.Tiling.LevelSearch.Reduced
open Finset
variable {i j k n m d x y : ℕ} {a b s c W : Finset ℕ} {gs hs : List Cell} {p : ℕ → ℕ}
variable {A : Finset Arc} {V : Finset ℕ}

structure Numbered (A : Finset Arc) (n : ℕ) (p : ℕ → ℕ) (t : List Arc) : Prop where
  trace : Trace A (range (n+1)) p t
  first : p 0 = 0
  last : p n = 1
  onto : (range (n+1)).image p = range (n+1)

theorem reduce (h : Profile A m n 2) (u : 0 < n) (q : (0,n) ∉ A) :
    ∃ t ∈ graphs m n, ∃ p, Numbered A n p t := by
  let W := range (n+1)
  let V := Ico 1 n
  let f := mass A W
  have f0 : 2 ≤ f 0 := by
    unfold f W
    rw [size_at h]
    exact h.start.trans (Nat.le_add_right _ _)
  have fn : 2 ≤ f n := by
    unfold f W
    rw [size_at h]
    exact h.finish.trans (Nat.le_add_left _ _)
  have lo := capacity h (zero_le n)
  have hi := capacity h (le_refl n)
  have hn := f0.trans lo
  have sz : #V = n-1 := Nat.card_Ico 1 n
  have z : 0 ∉ V := by simp [V]
  have w : n ∉ V := by simp [V]
  have r : W = insert 0 (insert n V) := by
    ext i
    simp only [W,V,mem_range,mem_insert,mem_Ico]
    omega
  have df : f 0 + f n + ∑ x ∈ V, f x = 2*m := by
    have k : ∑ x ∈ W, f x = 2*m := degree_sum h
    conv at k => lhs; arg 1; rw [r]
    rw [sum_insert (by simp [Ne.symm u.ne',z]),sum_insert w,← add_assoc] at k
    exact k
  have p (i) (v : i ∈ V) : 3 ≤ f i ∧ f i ≤ n-2+2 := by
    obtain ⟨l,s⟩ := mem_Ico.mp v
    rw [Nat.sub_add_cancel hn]
    exact ⟨middle h l s,capacity h s.le⟩
  obtain ⟨gs,e,sep,deg,c⟩ := cell_groups (A:=A) (W:=W) (r:=n-2) V p
  have eq : W = insert 0 (insert n (pool gs)) := by rw [e]; exact r
  have fg : (f 0,f n,shape gs) ∈ marks m n := by
    have a : f 0 ≤ n := lo
    have b : f n ≤ n := hi
    have l : f 0 + f n ≤ 2*m := by omega
    refine List.mem_flatMap.mpr ⟨f 0,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨f n,List.mem_range.mpr (by omega),?_⟩⟩
    rw [if_pos (decide_eq_true (show 2 ≤ f 0 ∧ 2 ≤ f n ∧ f 0 + f n ≤ 2*m from ⟨f0,fn,l⟩))]
    have v : 2*m-(f 0+f n) = ∑ x ∈ V, f x := by omega
    rw [v,← sz]
    exact List.mem_map.mpr ⟨shape gs,c,rfl⟩
  have reserved : edge 0 n ∉ A := by simpa [edge] using q
  obtain ⟨t,rt,p,tr,ps,pe,v⟩ := first_rows (i:=f 0) (j:=f n)
    (no_loop h) reserved u.ne (by rw [e];exact z) (by rw [e];exact w)
    sep (e ▸ sz : #(pool gs) = n-1) eq rfl rfl deg
  rw [show n-1+2 = n+1 by omega] at v
  exact ⟨t,List.mem_flatMap.mpr ⟨_,fg,rt⟩,p,tr,ps,pe,v⟩

variable {t : List Arc}

theorem Numbered.inj (h : Numbered A n p t) : Set.InjOn p ↑(range (n+1)) :=
  card_image_iff.mp (by rw [h.onto])

theorem Numbered.le (h : Numbered A n p t) (v : x ≤ n) : p x ≤ n := by
  have r := mem_image_of_mem p (mem_range.mpr (Nat.lt_succ_of_le v))
  rw [h.onto,mem_range] at r
  exact Nat.le_of_lt_succ r

theorem Numbered.internal (h : Numbered A n p t) (l : 0 < x) (u : x < n) : 2 ≤ p x := by
  have a : p x ≠ 0 := fun e => l.ne' (h.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
    (e.trans h.first.symm))
  have b : p x ≠ 1 := fun e => u.ne (h.inj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
    (e.trans h.last.symm))
  omega

end Xu.Tiling.LevelSearch.Reduced
