import XuGraph.Chapter06.FanLoad

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

namespace FanPalette

theorem repaint (s : G.FanPalette e c x y A B {y})
    (mr : r ∈ apartEdge e) (zr : G.ends r = s(x,u)) (nu : u ≠ y)
    (ha : a ∈ A) (m : G.Missing (apartEdge e) c u a) :
    G.FanPalette e (paintEdge c r a) x y (insert (c r) (A.erase a)) B {y} := by
  have xy := s.obstacle.loops.ne (show G.Adj x y from ⟨e,s.obstacle.ends⟩)
  have n : ¬G.Inc r y := by simp [Inc,zr,xy.symm,nu.symm]
  have z : apartEdge e \ {r} ⊆ apartEdge e := fun _ h => h.1
  have p := (s.obstacle.proper.mono z).fill zr ((s.free ha).restrict z) (m.restrict z)
  refine ⟨{s.obstacle with proper := p},?_,?_⟩
  · intro i h f l q b
    rcases mem_insert.mp h with rfl|o
    · by_cases k : f = r
      · subst f
        simp [paintEdge] at b
        exact s.free ha mr (by simp [Inc,zr]) b.symm
      rw [paintEdge,if_neg k] at b
      exact k (s.obstacle.proper l mr q (by simp [Inc,zr]) b)
    by_cases k : f = r
    · simp [paintEdge,k] at b
      exact (mem_erase.mp o).1 b.symm
    rw [paintEdge,if_neg k] at b
    exact s.free (mem_erase.mp o).2 l q b
  intro b r'
  obtain ⟨w,h,_,j⟩ := s.held r'
  have m' : w = y := h
  subst w
  refine ⟨y,rfl,.refl,fun f l q b => ?_⟩
  have fr : f ≠ r := by rintro rfl; exact n q
  rw [paintEdge,if_neg fr] at b
  exact j l q b

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem reject_free (s : G.FanPalette e c x y A B {y}) (ha : 3 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (fb : c f ∈ B)
    (h : k ≤ (A ∪ B).card + 2) (p : k ≤ (A ∪ B).card + (G.minorTips k x v {y}).card)
    (mr : r ∈ apartEdge e) (zr : G.ends r = s(x,u)) (nu : u ≠ y) (rc : c r ∉ A ∪ B)
    (fa : a ∈ A) (m : G.Missing (apartEdge e) c u a) : False := by
  have ra : c r ∉ A := fun w => rc (mem_union_left _ w)
  have rb : c r ∉ B := fun w => rc (mem_union_right _ w)
  have d := s.repaint mr zr nu fa m
  have q : (insert (c r) (A.erase a)).card = A.card := by
    rw [card_insert_of_notMem (fun l => ra (mem_erase.mp l).2),card_erase_of_mem fa]
    omega
  have z : (insert (c r) (A.erase a) ∪ B).card = (A ∪ B).card := by
    rw [d.card,s.card,q]
  have fr : f ≠ r := by rintro rfl; exact rb fb
  obtain ⟨t,g,o,t',cg⟩ := s.covers rfl ha mf xf fb h p rc
  have gr : g ≠ r := by
    intro a
    have b : G.Inc g x := by rw [a]; simp [Inc,zr]
    have n := s.obstacle.loops.ne (show G.Adj x v from ⟨f,xf⟩)
    simp [Inc,o.finish,n,o.outer.symm] at b
  have t₀ := d.forced rfl (by rwa [q]) o (by simpa [paintEdge,fr] using fb) t'
    (by rwa [z]) (by rwa [z])
  apply t₀
  exact mem_union_left _ (by simp [paintEdge,gr,cg])

end FanPalette

end Xu.UGraph
