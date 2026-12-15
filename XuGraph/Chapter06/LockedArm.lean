import XuGraph.Chapter06.PaletteRoom

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

namespace FanPalette

theorem fresh_one {α : Type*} {T : Finset α} (h : 2 ≤ T.card) (v : α) :
    ∃ a ∈ T, a ≠ v := by
  obtain ⟨a,ha,b,hb,n⟩ := one_lt_card.mp h
  by_cases e : a = v
  · exact ⟨b,hb,e ▸ n.symm⟩
  exact ⟨a,ha,e⟩

theorem fresh_two {α : Type*} [DecidableEq α] {T : Finset α} (h : 3 ≤ T.card) (v w : α) :
    ∃ a ∈ T, a ≠ v ∧ a ≠ w := by
  obtain ⟨a,ha,n⟩ := fresh_one (T := T.erase v) (by
    by_cases m : v ∈ T
    · rw [card_erase_of_mem m]; omega
    rw [erase_eq_of_notMem m]; omega) w
  exact ⟨a,(mem_erase.mp ha).2,(mem_erase.mp ha).1,n⟩

structure Arm (G : UGraph V E) (e f g : E) (x v t : V) (L : Set V) : Prop where
  first : f ∈ apartEdge e
  start : G.ends f = s(x,v)
  second : g ∈ apartEdge e
  finish : G.ends g = s(v,t)
  outer : t ≠ x
  notMem : t ∉ L

theorem Arm.root (h : Arm G e f g x v t L) : G.Inc f x := by simp [Inc,h.start]
theorem Arm.tip (h : Arm G e f g x v t L) : G.Inc g t := by simp [Inc,h.finish]

theorem switch_keeps (whole : Whole G (twoEdgeColors (apartEdge e) c a b) p)
    (mg : g ∈ apartEdge e) (tg : G.Inc g t) (m : c g ≠ a) (n : c g ≠ b) :
    outsideSwap c a b p.edgeSupport g = c g := by
  rw [BiTrail.outside whole mg tg,Equiv.swap_apply_of_ne_of_ne m n,ite_self]

theorem exclusive [Finite E] (s : G.FanPalette e c x y A B L) (ha : a ∈ A)
    (whole : Whole G (twoEdgeColors (apartEdge e) c a b) p) (base : x ∈ p.vertices)
    (nt : t ≠ x) (mt : t ∈ p.vertices)
    (q : G.Missing (apartEdge e) c t a ∨ G.Missing (apartEdge e) c t b)
    (nw : w ≠ x) (ne : w ≠ t)
    (r : G.Missing (apartEdge e) c w a ∨ G.Missing (apartEdge e) c w b) :
    w ∉ p.vertices := by
  intro mw
  have dx := BiTrail.endpoint s.obstacle.loops s.obstacle.proper whole base (.inl (s.free ha))
  have dt := BiTrail.endpoint s.obstacle.loops s.obstacle.proper whole mt q
  have dw := BiTrail.endpoint s.obstacle.loops s.obstacle.proper whole mw r
  grind

variable [Fintype E] [DecidableEq V]

theorem all_rest (s : G.FanPalette e c x y A B L) (na : 2 ≤ A.card)
    (r : Arm G e f g x v t L) (fb : c f ∈ B) (gc : c g ∈ A ∪ B)
    (h : k ≤ (A ∪ B).card + 2) (t' : G.degree t + 2 ≤ k) (b' : b ∉ A ∪ B) :
    G.Missing (apartEdge e) c t b := by
  by_contra m
  have z : (insert b (A ∪ B)).card ≤ G.degree t := by
    apply bound (c := c) (e := e) _ s.obstacle.loops
    intro i hi d
    rcases mem_insert.mp hi with rfl|p
    · exact m d
    exact s.path na r.first r.start r.second r.finish r.outer r.notMem fb gc d p
  rw [card_insert_of_notMem b'] at z
  omega

omit [DecidableEq V] in
theorem lock (s : G.FanPalette e c x y A B L) (na : 2 ≤ A.card)
    (r : Arm G e f g x v t L) (fb : c f ∈ B) (gc : c g ∈ A ∪ B)
    (ha : a ∈ A) (n : c g ≠ a) (b' : b ∉ A ∪ B)
    (mt : G.Missing (apartEdge e) c t b)
    (whole : Whole G (twoEdgeColors (apartEdge e) c a b) p) (base : x ∈ p.vertices) :
    t ∈ p.vertices := by
  by_contra out
  have d := s.away ha whole base
  have z := BiTrail.omitted whole mt
  rw [if_neg out,Equiv.swap_apply_right] at z
  have cf := (BiTrail.outside whole r.first r.root).trans (if_pos base)
  have cg := switch_keeps whole r.second r.tip n (by rintro u; exact b' (u ▸ gc))
  exact d.path na r.first r.start r.second r.finish r.outer r.notMem (by rwa [cf])
    (by rwa [cg]) z (mem_union_left _ ha)

theorem one_arm (s : G.FanPalette e c x y A B L) (na : 3 ≤ A.card)
    (o : Arm G e f g x v t L) (d : Arm G e f r x v w L)
    (fb : c f ∈ B) (gc : c g ∈ A ∪ B) (rc : c r ∈ A ∪ B)
    (h : k ≤ (A ∪ B).card + 2) (t' : G.degree t + 2 ≤ k) (w' : G.degree w + 2 ≤ k)
    (ne : w ≠ t) : False := by
  have ha : 2 ≤ A.card := by omega
  obtain ⟨a,fa,ag,ar⟩ := fresh_two na (c g) (c r)
  obtain ⟨b,mb⟩ := card_pos.mp (show 0 < (G.omittedColors (apartEdge e) c t).card by
    have := missing_degree s.obstacle.loops (apartEdge e) c t
    omega)
  have mt := mem_omittedColors.mp mb
  have b' : b ∉ A ∪ B := s.path ha o.first o.start o.second o.finish o.outer o.notMem fb gc mt
  have mw := s.all_rest ha d fb rc h w' b'
  have ab : a ≠ b := by rintro rfl; exact b' (mem_union_left _ fa)
  obtain ⟨_,_,p,base,whole⟩ := (s.obstacle.proper.thin ab).through s.obstacle.loops x
  have pt := s.lock ha o fb gc fa ag.symm b' mt whole base
  exact s.exclusive fa whole base o.outer pt (.inr mt) d.outer ne (.inr mw)
    (s.lock ha d fb rc fa ar.symm b' mw whole base)

end FanPalette

end Xu.UGraph
