import XuGraph.Chapter06.CrossColor

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {U : Finset V}

namespace FanPalette

theorem branches (s : G.FanPalette e c x y A B {y}) (ny : k < G.degree y + 2)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (d : G.degree v = k)
    (low : ¬(G.sparseTop k 1 x).Nonempty) :
    ∃ t g, Arm G e f g x v t {y} ∧ G.degree t + 2 ≤ k := by
  have r : 1 < (G.lightNear k v).card := lt_of_not_ge fun q =>
    low ⟨v,mem_sparseTop.mpr ⟨⟨⟨f,xf⟩,d⟩,q⟩⟩
  obtain ⟨t,m,n⟩ := fresh_one r x
  obtain ⟨a,u⟩ := mem_lightNear.mp m
  have b : t ≠ y := by rintro rfl; omega
  obtain ⟨g,o⟩ := s.reach_tip (t := t) rfl mf xf (mem_minorTips.mpr ⟨a,n,b,u⟩)
  exact ⟨t,g,o,u⟩

theorem lone_top (s : G.FanPalette e c x y A B {y}) (h : G.EdgeTight k) (ha : 3 ≤ A.card)
    (nb : 2 ≤ B.card) (z : k ≤ (A ∪ B).card + 1) (ny : k < G.degree y + 2)
    (all : G.omittedColors (apartEdge e) c x ⊆ A) : (G.sparseTop k 1 x).Nonempty := by
  by_cases a : ∃ u, G.Adj x u ∧ u ≠ y ∧ G.degree u < k
  · obtain ⟨u,b,n,d⟩ := a
    have j := s.two_small (m := 1) h ha nb (by omega) (by rw [if_neg (not_le.mpr ny)]; omega)
      (.inl z) b n d
    exact card_pos.mp (by omega)
  have top {r : E} {w : V} (mr : r ∈ apartEdge e) (xr : G.ends r = s(x,w)) :
      w ≠ y ∧ G.degree w = k := by
    have n : w ≠ y := by
      rintro rfl
      exact mr.2 (h.simple.2 (xr.trans s.obstacle.ends.symm))
    exact ⟨n,le_antisymm (h.bounded w) (le_of_not_gt fun q => a ⟨w,⟨r,xr⟩,n,q⟩)⟩
  by_contra low
  obtain ⟨v,p⟩ := card_pos.mp (lt_of_lt_of_le (by omega : 0 < B.card) (s.active_count h.simple))
  obtain ⟨f,mf,xf,fb⟩ := mem_active.mp p
  obtain ⟨n,d⟩ := top mf xf
  obtain ⟨t,g,o,dt⟩ := s.branches ny mf xf d low
  have gc : c g ∉ A ∪ B := by
    intro gc
    have := s.after_two (by omega) mf xf o.second o.finish o.outer o.notMem fb gc
    omega
  have use : ¬ G.Missing (apartEdge e) c x (c g) := fun q =>
    gc (mem_union_left _ (all (mem_omittedColors.mpr q)))
  unfold Missing at use
  push Not at use
  obtain ⟨r,mr,b,j⟩ := use
  obtain ⟨u,xr⟩ := Sym2.mem_iff_exists.mp b
  obtain ⟨w,l,o',dw⟩ := s.branches ny mr xr (top mr xr).2 low
  have wv : w ≠ v := by rintro rfl; omega
  exact s.sole_color (by omega) o o' fb (by rwa [j]) z dt dw n wv

end FanPalette

end Xu.UGraph
