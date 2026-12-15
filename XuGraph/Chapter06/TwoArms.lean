import XuGraph.Chapter06.LockedArm

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

namespace FanPalette

theorem stationary (c : E → Fin k) (p : Set E) (m : c g ≠ a) (n : c g ≠ b) :
    outsideSwap c a b p g = c g := by
  unfold outsideSwap
  simp only [Function.comp_apply,switchColors,Equiv.swap_apply_of_ne_of_ne m n,ite_self]

variable [Finite E]

theorem bring (s : G.FanPalette e c x y A B L) (ha : 2 ≤ A.card)
    (nw : w ≠ x) (mw : w ∉ L) (mi : G.Missing (apartEdge e) c w i)
    (ic : i ∈ A ∪ B) (ij : i ≠ j) :
    ∃ d a, G.FanPalette e d x y A B L ∧ a ∈ A ∧ a ≠ j ∧ G.Missing (apartEdge e) d w a ∧
      (∀ f ∈ apartEdge e, G.Inc f x → d f = c f) ∧
      (∀ g, c g ∉ A ∪ B ∨ c g = j → d g = c g) ∧
      (∀ t b, b ∉ A ∪ B → G.Missing (apartEdge e) c t b → G.Missing (apartEdge e) d t b) := by
  rcases mem_union.mp ic with ia|ib
  · exact ⟨c,i,s,ia,ij,mi,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h⟩
  obtain ⟨a,fa,ne⟩ := fresh_one ha j
  have ai : a ≠ i := by rintro rfl; exact s.disjoint fa ib
  obtain ⟨_,_,p,q,h⟩ := (s.obstacle.proper.thin ai).through s.obstacle.loops x
  refine ⟨_,a,s.away fa h q,fa,ne,?_,fun _ l r => (BiTrail.outside h l r).trans (if_pos q),?_,?_⟩
  · have r := BiTrail.omitted h mi
    rwa [if_neg (s.other_end fa ib h q nw mw (.inr mi)),Equiv.swap_apply_right] at r
  · intro g r
    apply stationary
    · rintro eq
      rcases r with b|b
      · exact b (eq.symm ▸ mem_union_left _ fa)
      exact ne (eq.symm.trans b)
    rintro eq
    rcases r with b|b
    · exact b (eq.symm ▸ mem_union_right _ ib)
    exact ij (eq.symm.trans b)
  intro z b r m
  have u : b ≠ a := by rintro rfl; exact r (mem_union_left _ fa)
  have v : b ≠ i := by rintro rfl; exact r (mem_union_right _ ib)
  simpa only [Equiv.swap_apply_of_ne_of_ne u v,ite_self] using BiTrail.omitted h m

end FanPalette

namespace FanPalette

variable [Fintype E] [DecidableEq V]

theorem block_free (s : G.FanPalette e c x y A B L) (na : 3 ≤ A.card)
    (o : Arm G e f g x v t L) (d : Arm G e f r x v w L)
    (fb : c f ∈ B) (gc : c g ∈ A ∪ B) (h : k ≤ (A ∪ B).card + 2)
    (t' : G.degree t + 2 ≤ k) (w' : G.degree w + 2 ≤ k) (ne : w ≠ t)
    (ha : a ∈ A) (ag : a ≠ c g) (mw : G.Missing (apartEdge e) c w a) : False := by
  have n : 2 ≤ A.card := by omega
  have rc : c r ∉ A ∪ B := fun q => s.one_arm na o d fb gc q h t' w' ne
  have mt := s.all_rest n o fb gc h t' rc
  have ar : a ≠ c r := by intro e; exact mw d.second d.tip e.symm
  obtain ⟨_,_,p,base,whole⟩ := (s.obstacle.proper.thin ar).through s.obstacle.loops x
  have pt := s.lock n o fb gc ha ag.symm rc mt whole base
  have pw := s.exclusive ha whole base o.outer pt (.inr mt) d.outer ne (.inl mw)
  have cf := (BiTrail.outside whole o.first o.root).trans (if_pos base)
  have cg := (BiTrail.outside whole o.second o.tip).trans (if_pos pt)
  have cr := BiTrail.outside whole d.second d.tip
  rw [if_neg pw,Equiv.swap_apply_right] at cr
  exact (s.away ha whole base).one_arm na o d (by rwa [cf]) (by rwa [cg])
    (by rw [cr]; exact mem_union_left _ ha) h t' w' ne

theorem two_arms (s : G.FanPalette e c x y A B L) (na : 3 ≤ A.card)
    (o : Arm G e f g x v t L) (d : Arm G e f r x v w L)
    (fb : c f ∈ B) (h : k ≤ (A ∪ B).card + 2)
    (t' : G.degree t + 2 ≤ k) (w' : G.degree w + 2 ≤ k) (ne : w ≠ t) :
    c g ∉ A ∪ B := by
  intro gc
  have n : 2 ≤ A.card := by omega
  have sz := missing_degree s.obstacle.loops (apartEdge e) c w
  obtain ⟨i,mi,ig⟩ := fresh_one
    (by omega : 2 ≤ (G.omittedColors (apartEdge e) c w).card) (c g)
  have mw := mem_omittedColors.mp mi
  by_cases ic : i ∈ A ∪ B
  · obtain ⟨_,_,s',ha,ag,ma,u,z,_⟩ := s.bring n d.outer d.notMem mw ic ig
    have fg := z g (.inr rfl)
    exact s'.block_free na o d (by rwa [u f o.first o.root]) (by rwa [fg]) h t' w' ne ha
      (by rwa [fg]) ma
  obtain ⟨a,ha,ag⟩ := fresh_one n (c g)
  have mt := s.all_rest n o fb gc h t' ic
  have ai : a ≠ i := by rintro rfl; exact ic (mem_union_left _ ha)
  obtain ⟨_,_,p,base,whole⟩ := (s.obstacle.proper.thin ai).through s.obstacle.loops x
  have pt := s.lock n o fb gc ha ag.symm ic mt whole base
  have pw := s.exclusive ha whole base o.outer pt (.inr mt) d.outer ne (.inr mw)
  have cf := (BiTrail.outside whole o.first o.root).trans (if_pos base)
  have cg := (BiTrail.outside whole o.second o.tip).trans (if_pos pt)
  have ma := BiTrail.omitted whole mw
  rw [if_neg pw,Equiv.swap_apply_right] at ma
  exact (s.away ha whole base).block_free na o d (by rwa [cf]) (by rwa [cg])
    h t' w' ne ha (by rwa [cg]) ma

end FanPalette

end Xu.UGraph
