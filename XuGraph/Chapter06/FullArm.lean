import XuGraph.Chapter06.PaintArm

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

variable [Fintype V] [Fintype E] [DecidableEq V]
namespace FanPalette

theorem reject_rest (s : G.FanPalette e c x y A B {y}) (ha : 3 ≤ A.card)
    (o : Arm G e f g x v t {y}) (fb : c f ∈ B) (t' : G.degree t + 2 ≤ k)
    (h : k ≤ (A ∪ B).card + 2) (p : k ≤ (A ∪ B).card + (G.minorTips k x v {y}).card)
    (mr : r ∈ apartEdge e) (zr : G.ends r = s(x,u)) (nu : u ≠ y) (rc : c r ∉ A ∪ B)
    (fa : a ∈ A) (ma : G.Missing (apartEdge e) c t a)
    (m : G.Missing (apartEdge e) c u (c g)) : False := by
  have ag : a ≠ c g := (ma o.second o.tip).symm
  have ux := (s.obstacle.loops.ne (show G.Adj x u from ⟨r,zr⟩)).symm
  have nt : u ≠ t := by rintro rfl; exact m o.second o.tip rfl
  obtain ⟨_,_,w,base,whole⟩ := (s.obstacle.proper.thin ag).through s.obstacle.loops x
  have cf := (BiTrail.outside whole o.first o.root).trans (if_pos base)
  have cr := (BiTrail.outside whole mr (by simp [Inc,zr] : G.Inc r x)).trans (if_pos base)
  have d := s.away fa whole base
  have pt : t ∈ w.vertices := by
    by_contra pt
    have cg := BiTrail.outside whole o.second o.tip
    rw [if_neg pt,Equiv.swap_apply_right] at cg
    exact d.forced rfl ha o (by rwa [cf]) t' h p (by rw [cg]; exact mem_union_left _ fa)
  have pu := s.exclusive fa whole base o.outer pt (.inl ma) ux nt (.inr m)
  have mu := BiTrail.omitted whole m
  rw [if_neg pu,Equiv.swap_apply_right] at mu
  exact d.reject_free ha o.first o.start (by rwa [cf]) h p mr zr nu (by rwa [cr]) fa mu

theorem full_arm (s : G.FanPalette e c x y A B {y}) (ha : 3 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v)) (fb : c f ∈ B)
    (h : k ≤ (A ∪ B).card + 2) (p : k ≤ (A ∪ B).card + (G.minorTips k x v {y}).card)
    (mr : r ∈ apartEdge e) (zr : G.ends r = s(x,u)) (nu : u ≠ y) (rc : c r ∉ A ∪ B) :
    k ≤ G.degree u := by
  by_contra! z
  have sz := missing_degree s.obstacle.loops (apartEdge e) c u
  obtain ⟨i,mi⟩ := card_pos.mp (by omega : 0 < (G.omittedColors (apartEdge e) c u).card)
  have mu := mem_omittedColors.mp mi
  have ix : G.Inc f x := by simp [Inc,xf]
  have ir : G.Inc r x := by simp [Inc,zr]
  have n : i ≠ c r := (mu mr (by simp [Inc,zr])).symm
  by_cases ic : i ∈ A ∪ B
  · have ux := (s.obstacle.loops.ne (show G.Adj x u from ⟨r,zr⟩)).symm
    obtain ⟨_,a,s',a',_,ma,l,_⟩ := s.bring (by omega) ux (by simpa using nu : u ∉ ({y} : Set V))
      mu ic n
    exact s'.reject_free ha mf xf (by rwa [l f mf ix]) h p mr zr nu (by rwa [l r mr ir]) a' ma
  obtain ⟨t,g,o,t',cg⟩ := s.covers rfl ha mf xf fb h p ic
  have count := missing_degree s.obstacle.loops (apartEdge e) c t
  obtain ⟨j,mj,nj⟩ := fresh_one (by omega : 2 ≤ (G.omittedColors (apartEdge e) c t).card) (c r)
  have mt := mem_omittedColors.mp mj
  have ni : j ≠ i := by rw [← cg]; exact (mt o.second o.tip).symm
  have jc := rest_two h ic rc n ni nj
  obtain ⟨_,a,s',a',_,ma,l,q,m⟩ := s.bring (by omega) o.outer o.notMem mt jc ni
  have dg := q g (.inr cg)
  exact s'.reject_rest ha o (by rwa [l f mf ix]) t' h p mr zr nu (by rwa [l r mr ir]) a' ma
    (by rw [dg,cg]; exact m u i ic mu)

end FanPalette

end Xu.UGraph
