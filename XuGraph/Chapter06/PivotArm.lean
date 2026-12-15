import XuGraph.Chapter06.FanFinish

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

namespace FanPalette

theorem pivot (s : G.FanPalette e c x y A B {y}) (o : Arm G e f g x v t {y})
    (fb : c f ∈ B) (gc : c g ∉ A ∪ B) (n : v ≠ y)
    (m : G.Missing (apartEdge e) c t (c f)) :
    ∃ d, G.FanPalette f d x v A {c g} {v} ∧
      (∀ r ∈ apartEdge e, r ≠ g → d r = c r) ∧
      (∀ w i, i ≠ c f → G.Missing (apartEdge e) c w i → G.Missing (apartEdge f) d w i) := by
  let d := paintEdge c e (c f)
  let d' := paintEdge d g (c f)
  obtain ⟨w,h,_,r⟩ := s.held fb
  have wy : w = y := h
  subst w
  have he := s.obstacle.ends
  have n' := (s.obstacle.outside (s.star o.first o.start fb)).symm
  have p : G.EdgeProper (apartEdge f) d :=
    s.obstacle.proper.shift he o.start (Ne.symm o.first.2) trivial r
  have z : G.Missing (apartEdge f) d v (c f) := by
    intro a l i q
    by_cases k : a = e
    · simp [Inc,k,he,n',n] at i
    simp only [d,paintEdge,if_neg k] at q
    exact l.2 (s.obstacle.proper ⟨trivial,k⟩ o.first i (by simp [Inc,o.start]) q)
  have z' : G.Missing (apartEdge f) d t (c f) := by
    intro a _ i q
    by_cases k : a = e
    · have ty : t ≠ y := o.notMem
      simp [Inc,k,he,o.outer,ty] at i
    exact m ⟨trivial,k⟩ i (by simpa [d,paintEdge,k] using q)
  have sub : apartEdge f \ {g} ⊆ apartEdge f := fun _ h => h.1
  have p' : G.EdgeProper (apartEdge f) d' :=
    (p.mono sub).fill o.finish (z.restrict sub) (z'.restrict sub)
  have gf : g ≠ f := by
    intro q
    exact gc (mem_union_right _ (q.symm ▸ fb))
  have fg : c f ≠ c g := by intro q; exact gc (mem_union_right _ (q ▸ fb))
  have keep : ∀ w i, i ≠ c f → G.Missing (apartEdge e) c w i → G.Missing (apartEdge f) d' w i := by
    intro w i ne mi a _ u b
    by_cases ag : a = g
    · exact ne (by simpa [d',paintEdge,ag] using b.symm)
    by_cases ae : a = e
    · exact ne (by simpa [d',d,paintEdge,ag,ae] using b.symm)
    exact mi ⟨trivial,ae⟩ u (by simpa [d',d,paintEdge,ag,ae] using b)
  refine ⟨d',⟨⟨s.obstacle.loops,trivial,o.start,p',s.obstacle.stuck⟩,?_,?_⟩,?_,keep⟩
  · intro a ha
    exact keep x a (s.free ha o.first o.root).symm (s.free ha)
  · intro b mb
    rw [mem_singleton.mp mb]
    refine ⟨v,rfl,.refl,?_⟩
    intro a h q u
    by_cases ag : a = g
    · exact fg (by simpa [d',paintEdge,ag] using u)
    have dg : d g = c g := if_neg o.second.2
    have da : d a = c g := by simpa [d',paintEdge,ag] using u
    exact ag (p h ⟨trivial,gf⟩ q (by simp [Inc,o.finish]) (da.trans dg.symm))
  intro a h z
  have ae : a ≠ e := h.2
  simp [d',d,paintEdge,z,ae]

theorem cross_arm [Finite E] {l : E} (s : G.FanPalette e c x y A B {y}) (ha : 2 ≤ A.card)
    (o : Arm G e f g x v t {y}) (d : Arm G e r l x u w {y})
    (fb : c f ∈ B) (gc : c g ∉ A ∪ B) (eq : c r = c g) (la : c l ∈ A)
    (n : v ≠ y) (wv : w ≠ v)
    (m : G.Missing (apartEdge e) c t (c f)) (mw : G.Missing (apartEdge e) c w i)
    (ic : i ∈ A ∪ ({c g} : Finset (Fin k))) : False := by
  obtain ⟨d',s',h,k⟩ := s.pivot o fb gc n m
  have fg : c f ≠ c g := by intro q; exact gc (mem_union_right _ (q ▸ fb))
  have rf : r ≠ f := by rintro rfl; exact fg eq
  have rg : r ≠ g := by
    intro z
    have p := d.root
    rw [z] at p
    have nx := s.obstacle.outside (s.star o.first o.start fb)
    simp [Inc,o.finish,nx,o.outer.symm] at p
  have lg : l ≠ g := by rintro rfl; exact gc (mem_union_left _ la)
  have lf : l ≠ f := by rintro rfl; exact s.disjoint la fb
  have ni : i ≠ c f := by
    intro e'
    rw [e'] at ic
    rcases mem_union.mp ic with a|b
    · exact s.disjoint a fb
    exact fg (mem_singleton.mp b)
  exact s'.path ha ⟨trivial,rf⟩ d.start ⟨trivial,lf⟩ d.finish d.outer wv
    (by rw [h r d.first rg]; exact mem_singleton.mpr eq)
    (by rw [h l d.second lg]; exact mem_union_left _ la) (k w i ni mw) ic

end FanPalette

end Xu.UGraph
