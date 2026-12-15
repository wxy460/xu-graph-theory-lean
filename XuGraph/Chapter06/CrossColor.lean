import XuGraph.Chapter06.AlignArm

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

namespace FanPalette
variable [Fintype E] [DecidableEq V] {l : E}

theorem aligned (s : G.FanPalette e c x y A B {y}) (ha : 2 ≤ A.card)
    (o : Arm G e f g x v t {y}) (d : Arm G e r l x u w {y})
    (fb : c f ∈ B) (gc : c g ∉ A ∪ B) (eq : c r = c g) (la : c l ∈ A)
    (h : k ≤ (A ∪ B).card + 1) (p : G.degree w + 2 ≤ k) (n : v ≠ y) (wv : w ≠ v)
    (m : G.Missing (apartEdge e) c t (c f)) : False := by
  have count := missing_degree s.obstacle.loops (apartEdge e) c w
  obtain ⟨i,mi,ne⟩ := fresh_one (by omega : 2 ≤ (G.omittedColors (apartEdge e) c w).card) (c f)
  have mw := mem_omittedColors.mp mi
  by_cases z : i ∈ A ∪ ({c g} : Finset (Fin k))
  · exact s.cross_arm ha o d fb gc eq la n wv m mw z
  have ig : i ≠ c g := by rintro rfl; exact z (mem_union_right _ (mem_singleton_self _))
  have ib := (mem_union.mp (rest_one h gc ig)).resolve_left (fun j => z (mem_union_left _ j))
  obtain ⟨a,fa,al⟩ := fresh_one ha (c l)
  obtain ⟨c',s',j,k,b,_,u⟩ := s.edit fa ib d.outer d.notMem (.inr mw)
  have q := u _ mw
  rw [Equiv.swap_apply_right] at q
  have fl : c f ≠ a := by rintro rfl; exact s.disjoint fa fb
  have cf := j f o.first o.root
  have cg := k g (offA gc fa) (offB gc ib)
  have cl := k l al.symm (mw d.second d.tip)
  exact s'.cross_arm ha o d (by rwa [cf]) (by rwa [cg]) (by rwa [j r d.first d.root,cg])
    (by rwa [cl]) n wv (by rw [cf]; exact b _ _ fl ne.symm m) q (mem_union_left _ fa)

theorem sole_color (s : G.FanPalette e c x y A B {y}) (ha : 2 ≤ A.card)
    (o : Arm G e f g x v t {y}) (d : Arm G e r l x u w {y})
    (fb : c f ∈ B) (rc : c r ∉ A ∪ B) (h : k ≤ (A ∪ B).card + 1)
    (dt : G.degree t + 2 ≤ k) (dw : G.degree w + 2 ≤ k) (n : v ≠ y) (wv : w ≠ v) :
    False := by
  have gc : c g ∉ A ∪ B := by
    intro gc
    have := s.after_two ha o.first o.start o.second o.finish o.outer o.notMem fb gc
    omega
  have eq : c r = c g := by by_contra q; exact rc (rest_one h gc q)
  obtain ⟨_,s₁,b₁,g₁,q₁,p₁⟩ := s.align_first ha o d fb gc eq h dw
  obtain ⟨_,s₂,b₂,g₂,q₂,p₂,m⟩ := s₁.align_second ha o d b₁ g₁ q₁ p₁ h dt
  exact s₂.aligned ha o d b₂ g₂ q₂ p₂ h dw n wv m

end FanPalette

end Xu.UGraph
