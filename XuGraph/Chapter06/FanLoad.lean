import XuGraph.Chapter06.TwoArms

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

variable [Fintype V] [Fintype E] [DecidableEq V]

noncomputable def minorTips (G : UGraph V E) (k : ℕ) (x v : V) (L : Set V) :=
  (G.near v).filter fun t => t ≠ x ∧ t ∉ L ∧ G.degree t + 2 ≤ k

@[simp] theorem mem_minorTips :
    t ∈ G.minorTips k x v L ↔ G.Adj v t ∧ t ≠ x ∧ t ∉ L ∧ G.degree t + 2 ≤ k := by
  simp [minorTips]

namespace FanPalette

theorem reach_tip (s : G.FanPalette e c x y A B L) (yl : y ∈ L) (mf : f ∈ apartEdge e)
    (xf : G.ends f = s(x,v)) (mt : t ∈ G.minorTips k x v L) :
    ∃ g, Arm G e f g x v t L := by
  obtain ⟨⟨g,h⟩,n,l,_⟩ := mem_minorTips.mp mt
  exact ⟨g,mf,xf,EdgeTight.separate_edge s.obstacle.ends h n (by rintro rfl; exact l yl),h,n,l⟩

theorem forced (s : G.FanPalette e c x y A B L) (yl : y ∈ L) (ha : 3 ≤ A.card)
    (o : Arm G e f g x v t L) (fb : c f ∈ B) (d : G.degree t + 2 ≤ k)
    (h : k ≤ (A ∪ B).card + 2) (p : k ≤ (A ∪ B).card + (G.minorTips k x v L).card) :
    c g ∉ A ∪ B := by
  intro gc
  have q := s.after_two (by omega) o.first o.start o.second o.finish o.outer o.notMem fb gc
  obtain ⟨w,m,n⟩ := fresh_one (by omega : 2 ≤ (G.minorTips k x v L).card) t
  obtain ⟨r,z⟩ := s.reach_tip yl o.first o.start m
  exact s.two_arms ha o z fb h d (mem_minorTips.mp m).2.2.2 n gc

theorem covers (s : G.FanPalette e c x y A B L) (yl : y ∈ L) (ha : 3 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (fb : c f ∈ B)
    (h : k ≤ (A ∪ B).card + 2) (p : k ≤ (A ∪ B).card + (G.minorTips k x v L).card)
    (ic : i ∉ A ∪ B) :
    ∃ t g, Arm G e f g x v t L ∧ G.degree t + 2 ≤ k ∧ c g = i := by
  have z := card_le_univ (insert i (A ∪ B))
  rw [card_insert_of_notMem ic,Fintype.card_fin] at z
  obtain ⟨t,m⟩ := card_pos.mp (by omega : 0 < (G.minorTips k x v L).card)
  obtain ⟨g,u⟩ := s.reach_tip yl mf xf m
  have t' := (mem_minorTips.mp m).2.2.2
  by_cases a : c g = i
  · exact ⟨t,g,u,t',a⟩
  have cg := s.forced yl ha u fb t' h p
  have count : 2 ≤ (G.minorTips k x v L).card := by
    by_contra! b
    exact cg (rest_one (by omega) ic a)
  obtain ⟨w,n,l⟩ := fresh_one count t
  obtain ⟨r,o⟩ := s.reach_tip yl mf xf n
  have w' := (mem_minorTips.mp n).2.2.2
  refine ⟨w,r,o,w',?_⟩
  by_contra b
  exact s.forced yl ha o fb w' h p (rest_two h cg ic a (s.distinct l o.second u.second
    o.finish u.finish) b)

theorem limit (s : G.FanPalette e c x y A B L) (yl : y ∈ L) (ha : 2 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (fb : c f ∈ B)
    (h : k ≤ (A ∪ B).card + 1) :
    (A ∪ B).card + (G.minorTips k x v L).card ≤ k := by
  have z := card_le_univ (A ∪ B)
  rw [Fintype.card_fin] at z
  by_contra! q
  obtain ⟨t,m⟩ := card_pos.mp (by omega : 0 < (G.minorTips k x v L).card)
  obtain ⟨g,u⟩ := s.reach_tip yl mf xf m
  have t' := (mem_minorTips.mp m).2.2.2
  have cg : c g ∉ A ∪ B := by
    intro i
    have := s.after_two ha mf xf u.second u.finish u.outer u.notMem fb i
    omega
  have j := card_le_univ (insert (c g) (A ∪ B))
  rw [Fintype.card_fin,card_insert_of_notMem cg] at j
  obtain ⟨w,n,l⟩ := fresh_one (by omega : 2 ≤ (G.minorTips k x v L).card) t
  obtain ⟨r,o⟩ := s.reach_tip yl mf xf n
  have w' := (mem_minorTips.mp n).2.2.2
  have b := s.distinct l o.second u.second o.finish u.finish
  have := s.after_two ha mf xf o.second o.finish o.outer o.notMem fb (rest_one h cg b)
  omega

end FanPalette

end Xu.UGraph
