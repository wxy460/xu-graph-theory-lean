import XuGraph.Chapter06.FanLight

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

theorem continue_at (s : G.FanPalette e c x y A B U) (ha : 2 ≤ A.card)
    (yl : y ∈ U) (nb : U.card + 1 ≤ B.card)
    (z : k + (U.filter fun t => G.degree t + 2 ≤ k).card ≤ (A ∪ B).card + m)
    (o : v ∈ active G e c x B \ U) (lt : G.degree v < k) (hd : k < G.degree v + 2) :
    ∃ D : Finset (Fin k), G.FanPalette e c x y A D (↑(insert v U : Finset V)) ∧
      y ∈ (insert v U : Finset V) ∧ (insert v U : Finset V).card + 1 ≤ D.card ∧
      (A ∪ B).card < (A ∪ D).card ∧
      k + 1 + ((insert v U : Finset V).filter fun t => G.degree t + 2 ≤ k).card ≤
        (A ∪ D).card + m := by
  obtain ⟨p,q⟩ := mem_sdiff.mp o
  obtain ⟨f,mf,xf,fb⟩ := mem_active.mp p
  let D := B ∪ G.omittedColors (apartEdge e) c v
  have j : G.FanPalette e c x y A D (↑(insert v U : Finset V)) := by
    rw [coe_insert]
    exact s.extend mf xf fb
  have z' : B.card + k ≤ D.card + G.degree v :=
    s.grow (card_pos.mp (by omega)) mf xf fb q
  have n : (A ∪ B).card < (A ∪ D).card := by rw [s.card,j.card]; omega
  refine ⟨D,j,mem_insert_of_mem yl,?_,n,?_⟩
  · rw [card_insert_of_notMem q]
    omega
  rw [filter_insert,if_neg (not_le.mpr hd)]
  omega

theorem finish {B : Finset (Fin k)} {U : Finset V} (s : G.FanPalette e c x y A B U) (h : G.EdgeTight k) (ha : 2 ≤ A.card)
    (yl : y ∈ U) (nb : U.card + 1 ≤ B.card) (z : k ≤ (A ∪ B).card + 1)
    (q : k + 1 + (U.filter fun t => G.degree t + 2 ≤ k).card ≤ (A ∪ B).card + m) :
    2 ≤ (G.sparseTop k m x).card := by
  by_cases a : ∃ v ∈ active G e c x B \ U, G.degree v < k
  · obtain ⟨v,v',n⟩ := a
    obtain ⟨b,r⟩ := mem_sdiff.mp v'
    obtain ⟨f,mf,xf,fb⟩ := mem_active.mp b
    have d := s.adjacent (card_pos.mp (by omega)) mf xf fb r
    obtain ⟨D,j,y₁,l,p,c'⟩ := s.continue_at (m := m) ha yl nb (by omega) v' n (by omega)
    exact j.finish h ha y₁ l (by omega) c'
  apply (s.active_left h.simple yl nb).trans
  apply card_le_card
  intro v v'
  obtain ⟨b,r⟩ := mem_sdiff.mp v'
  obtain ⟨f,mf,xf,fb⟩ := mem_active.mp b
  have t := h.bounded v
  have le : k ≤ G.degree v := le_of_not_gt fun d => a ⟨v,v',d⟩
  have u := s.limit yl ha mf xf fb z
  have w := G.light_bound k x v U
  exact mem_sparseTop.mpr ⟨⟨⟨f,xf⟩,le_antisymm t le⟩,by omega⟩
termination_by k - (A ∪ B).card
decreasing_by
  have e := card_le_univ (A ∪ D)
  rw [Fintype.card_fin] at e
  omega

theorem two_small (s : G.FanPalette e c x y A B {y}) (h : G.EdgeTight k) (ha : 3 ≤ A.card)
    (nb : 2 ≤ B.card) (z : k ≤ (A ∪ B).card + 2)
    (q : k + (if G.degree y + 2 ≤ k then 1 else 0) ≤ (A ∪ B).card + m)
    (a : k ≤ (A ∪ B).card + 1 ∨ ∀ w, G.Adj x w → k < G.degree w + 2)
    (b : G.Adj x u) (nu : u ≠ y) (p : G.degree u < k) :
    2 ≤ (G.sparseTop k m x).card := by
  let U : Finset V := {y}
  have s' : G.FanPalette e c x y A B U := by simpa [U] using s
  have yl : y ∈ U := mem_singleton_self _
  have nb' : U.card + 1 ≤ B.card := by simpa [U] using nb
  have l : (U.filter fun t => G.degree t + 2 ≤ k).card = if G.degree y + 2 ≤ k then 1 else 0 := by
    unfold U
    rw [card_filter,sum_singleton]
  by_cases i : ∃ v ∈ active G e c x B \ U, G.degree v < k
  · obtain ⟨v,v',n⟩ := i
    obtain ⟨b,r⟩ := mem_sdiff.mp v'
    obtain ⟨f,mf,xf,fb⟩ := mem_active.mp b
    have d := s'.adjacent (card_pos.mp (by omega)) mf xf fb r
    have hd : k < G.degree v + 2 := a.elim (fun _ => by omega) fun j => j v ⟨f,xf⟩
    obtain ⟨D,j,y₁,b',o,c'⟩ := s'.continue_at (m := m) (by omega) yl nb'
      (by rw [l]; exact q) v' n hd
    exact j.finish h (by omega) y₁ b' (by omega) c'
  obtain ⟨r,xr⟩ := b
  have mr := EdgeTight.separate_edge s.obstacle.ends xr (Loopless.ne h.simple.1 (show G.Adj x u from ⟨r,xr⟩)).symm nu
  have rc : c r ∉ A ∪ B := by
    intro c'
    exact i ⟨u,mem_sdiff.mpr ⟨mem_active.mpr ⟨r,mr,xr,s.neighbor mr xr c'⟩,by simpa [U] using nu⟩,p⟩
  apply (s.active_left h.simple yl nb').trans
  apply card_le_card
  intro v v'
  obtain ⟨b,r'⟩ := mem_sdiff.mp v'
  obtain ⟨f,mf,xf,fb⟩ := mem_active.mp b
  have t := h.bounded v
  have le : k ≤ G.degree v := le_of_not_gt fun d => i ⟨v,v',d⟩
  have u' : (A ∪ B).card + (G.minorTips k x v {y}).card < k := lt_of_not_ge fun n =>
    p.not_ge (s.full_arm ha mf xf fb z n mr xr nu rc)
  have w := G.light_bound k x v U
  rw [l,show (↑U : Set V) = {y} by simp [U]] at w
  exact mem_sparseTop.mpr ⟨⟨⟨f,xf⟩,le_antisymm t le⟩,by omega⟩

end FanPalette

end Xu.UGraph
