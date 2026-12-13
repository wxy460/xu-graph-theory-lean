import XuGraph.Chapter04.CubeFloor
import Mathlib.Data.Finset.Max

namespace Xu.Dissection
open Xu.Tiling Set
noncomputable section

theorem fit_interval {l r a b c d u : ℝ} (g : l < a) (h : b < r) (p : a < u ∧ u < b)
    (q : c ≤ u ∧ u ≤ d) (m : ∀ x, l ≤ x → x ≤ r → c < x → x < d → a ≤ x ∧ x ≤ b) :
    a ≤ c ∧ d ≤ b := by
  constructor
  · by_contra! e
    obtain ⟨x,x1,x2⟩ := exists_between (max_lt g e)
    obtain ⟨x3,x4⟩ := max_lt_iff.mp x1
    exact x2.not_ge (m x x3.le (by linarith [p.1,p.2]) x4 (by linarith [p.1,q.2])).1
  by_contra! e
  obtain ⟨x,x1,x2⟩ := exists_between (lt_min h e)
  obtain ⟨x3,x4⟩ := lt_min_iff.mp x2
  exact x1.not_ge (m x (by linarith [p.1,p.2]) x3.le (by linarith [p.2,q.1]) x4).2

theorem between_intervals {a b c d u : ℝ} (e : c < d)
    (p : a < u ∧ u < b) (q : c ≤ u ∧ u ≤ d) :
    ∃ x, a < x ∧ x < b ∧ c < x ∧ x < d := by
  obtain ⟨x,m,n⟩ := exists_between (max_lt (lt_min (p.1.trans p.2) (p.1.trans_le q.2))
    (lt_min (q.1.trans_lt p.2) e))
  exact ⟨x,(max_lt_iff.mp m).1,(lt_min_iff.mp n).1,(max_lt_iff.mp m).2,(lt_min_iff.mp n).2⟩

theorem confined {p t q : Tile} {x y : ℝ}
    (g : p.left < t.left ∧ t.right < p.right ∧ p.top < t.top ∧ t.bottom < p.bottom)
    (m : deep t x y) (n : foot q x y) (r : 0 < q.side)
    (h : ∀ u v, foot p u v → deep q u v → foot t u v) :
    q.Fits t.left t.right t.top t.bottom := by
  obtain ⟨a,b,c,d⟩ := g
  obtain ⟨x1,x2,y1,y2⟩ := m
  obtain ⟨x3,x4,y3,y4⟩ := n
  obtain ⟨u,u1,u2,u3,u4⟩ := between_intervals (lt_add_of_pos_right _ r : q.left < q.right)
    ⟨x1,x2⟩ ⟨x3,x4⟩
  obtain ⟨v,v1,v2,v3,v4⟩ := between_intervals (lt_add_of_pos_right _ r : q.top < q.bottom)
    ⟨y1,y2⟩ ⟨y3,y4⟩
  have l := fit_interval a b ⟨x1,x2⟩ ⟨x3,x4⟩ (by
    intro w l1 l2 l3 l4
    obtain ⟨j,k,_⟩ := h w v ⟨l1,l2,(c.trans v1).le,(v2.trans d).le⟩ ⟨l3,l4,v3,v4⟩
    exact ⟨j,k⟩)
  have f := fit_interval c d ⟨y1,y2⟩ ⟨y3,y4⟩ (by
    intro w l1 l2 l3 l4
    exact (h u w ⟨(a.trans u1).le,(u2.trans b).le,l1,l2⟩ ⟨u3,u4,l3,l4⟩).2.2)
  exact ⟨r,l.1,l.2,f⟩

structure Stack {E : Type*} (t : E → Tile) (z : E → ℝ) (w : ℝ) : Prop where
  pos : 0 < w
  fits : ∀ i, (t i).Fits 0 w 0 w ∧ 0 ≤ z i ∧ z i+(t i).side ≤ w
  small : ∀ i, (t i).side < w
  unique : Function.Injective fun i => (t i).side
  cover : ∀ x y b, 0 ≤ x → x ≤ w → 0 ≤ y → y ≤ w → 0 ≤ b → b ≤ w →
    ∃ i, foot (t i) x y ∧ z i ≤ b ∧ b ≤ z i+(t i).side
  apart : ∀ i j x y b, foot (t i) x y → z i ≤ b → b ≤ z i+(t i).side →
    deep (t j) x y → z j < b → b < z j+(t j).side → i = j

variable {E : Type*} {t : E → Tile} {z : E → ℝ} {w : ℝ} {i : E} {S : Set E} {p : Tile}

theorem Stack.same (h : Stack t z w) (f : ∀ i ∈ S, (t i).Fits p.left p.right p.top p.bottom)
    (s : ∀ i ∈ S, (t i).side < p.side) (l : 0 < p.side)
    (c : ∀ x y, foot p x y → ∃ i ∈ S, foot (t i) x y)
    {b : ℝ} (k : ∀ i ∈ S, z i = b) : Floor t S p := by
  refine ⟨l,f,s,c,?_⟩
  intro i m j n x y a d
  have u := (h.fits i).1.1
  have v := (h.fits j).1.1
  obtain ⟨r,r1,r2⟩ := exists_between (lt_min u v)
  obtain ⟨e,g⟩ := lt_min_iff.mp r2
  exact h.apart i j x y (b+r) a (by rw [k i m];linarith) (by rw [k i m];linarith)
    d (by rw [k j n];linarith) (by rw [k j n];linarith)

theorem Stack.first (h : Stack t z w) :
    Floor t {i | z i = 0} ⟨0,0,w⟩ := by
  apply h.same (b := 0) _ (fun i _ => h.small i) h.pos _ (fun _ m => m)
  · intro i _
    simpa [Tile.right,Tile.bottom] using (h.fits i).1
  intro x y m
  simp only [foot,Tile.right,Tile.bottom,zero_add] at m
  obtain ⟨i,a,b,_⟩ := h.cover x y 0 m.1 m.2.1 m.2.2.1 m.2.2.2 le_rfl h.pos.le
  exact ⟨i,le_antisymm b (h.fits i).2.1,a⟩

theorem Stack.next_base (h : Stack t z w) {j : E} {x y : ℝ}
    (m : deep (t i) x y) (n : foot (t j) x y)
    (a : z j ≤ z i+(t i).side) (b : z i+(t i).side < z j+(t j).side) :
    z j = z i+(t i).side := by
  by_contra g
  have l : z i < z i+(t i).side := lt_add_of_pos_right _ (h.fits i).1.1
  obtain ⟨r,u,v⟩ := exists_between (max_lt (lt_of_le_of_ne a g) l)
  have eq := h.apart j i x y r n (max_lt_iff.mp u).1.le (v.trans b).le m
    (max_lt_iff.mp u).2 v
  subst j
  exact lt_irrefl _ b

variable [Finite E]

theorem Stack.space (h : Stack t z w) (f : Floor t S p) (a : Lightest t S i)
    (k : ∀ j ∈ S, z j = z i) : z i+(t i).side < w := by
  have b := (f.gaps a).2.1
  obtain ⟨j,m,n,_⟩ := f.east a.mem b
  have q := (h.fits j).2.2
  rw [k j m] at q
  exact (add_lt_add_right (a.lt j m n) _).trans_le q

omit [Finite E] in
theorem Stack.room (h : Stack t z w) (f : Floor t S p) (a : Lightest t S i)
    (k : ∀ l ∈ S, z l = z i) {j : E} (g : z j = z i+(t i).side)
    (x y : ℝ) (r : foot p x y) (s : deep (t j) x y) : foot (t i) x y := by
  obtain ⟨l,m,n⟩ := f.cover x y r
  by_cases e : l = i
  · exact e ▸ n
  have d := a.lt l m e
  have q := k l m
  have u := (h.fits j).1.1
  have v := (h.fits i).1.1
  obtain ⟨b,o,p'⟩ := exists_between (lt_min (show z j < z l+(t l).side by linarith)
    (show z j < z j+(t j).side by linarith))
  obtain ⟨t1,t2⟩ := lt_min_iff.mp p'
  have w' := h.apart l j x y b n (by linarith) t1.le s o t2
  subst l
  linarith

end
end Xu.Dissection
