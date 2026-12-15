import XuGraph.Chapter06.FanPalette

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {u v w t : V} {g : E} {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}
  {d : E → Fin k} {p : G.Walk u w}

namespace FanPalette
variable [Finite E]

theorem switch_at (s : G.FanPalette e c x y A B L)
    (ab : (a ∈ A ∧ b ∈ B) ∨ (b ∈ A ∧ a ∈ B)) (nt : t ≠ x) (out : t ∉ L)
    (m : G.Missing (apartEdge e) c t a) :
    ∃ d, G.FanPalette e d x y A B L ∧
      (∀ f ∈ apartEdge e, G.Inc f x → d f = c f) ∧
      G.Missing (apartEdge e) d t b ∧
      (∀ g ∈ apartEdge e, G.Inc g t → d g = Equiv.swap a b (c g)) := by
  have h : ∃ d, G.FanPalette e d x y A B L ∧
      (∀ f ∈ apartEdge e, G.Inc f x → d f = c f) ∧
      (∀ g ∈ apartEdge e, G.Inc g t → d g = Equiv.swap a b (c g)) := by
    rcases ab with ⟨i,j⟩|⟨j,i⟩
    · exact s.swap i j nt out (.inl m)
    rw [Equiv.swap_comm a b]
    exact s.swap j i nt out (.inr m)
  obtain ⟨d,h,l,r⟩ := h
  refine ⟨d,h,l,fun g q v e => m q v ((Equiv.swap a b).injective ?_),r⟩
  rw [← r g q v, e, Equiv.swap_apply_left]

theorem short (s : G.FanPalette e c x y A B L)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (ga : c g ∈ A)
    (m : G.Missing (apartEdge e) c t (c f)) : False := by
  have neq : c g ≠ c f := fun eq => s.disjoint (eq ▸ ga) fb
  obtain ⟨_,_,p,h,w⟩ := (s.obstacle.proper.thin neq).through s.obstacle.loops x
  have q := w.2.2 _ h f ⟨mf,.inr rfl⟩ (by simp [Inc,xf])
  have r : v ∈ p.vertices :=
    p.vertex_of_edge (ends := G.ends) (fun _ _ _ u => u) q (by simp [xf])
  have b := w.2.2 _ r g ⟨mg,.inl rfl⟩ (by simp [Inc,tg])
  apply s.other_end ga fb w h nt out (.inr m)
  exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ u => u) b (by simp [tg])

theorem into_free (s : G.FanPalette e c x y A B L) (h : 2 ≤ A.card)
    (nt : t ≠ x) (out : t ∉ L) (g₀ : g ∈ apartEdge e) (tg : G.Inc g t)
    (mi : G.Missing (apartEdge e) c t i) (qi : i ∈ A ∪ B) :
    ∃ d, G.FanPalette e d x y A B L ∧
      (∀ f ∈ apartEdge e, G.Inc f x → d f = c f) ∧ d g = c g ∧
      ∃ a ∈ A, G.Missing (apartEdge e) d t a := by
  rcases Finset.mem_union.mp qi with z|z
  · exact ⟨c,s,fun _ _ _ => rfl,rfl,i,z,mi⟩
  obtain ⟨a,p⟩ := Finset.card_pos.mp (show 0 < (A.erase (c g)).card by
    by_cases z : c g ∈ A
    · rw [Finset.card_erase_of_mem z]; omega
    rw [Finset.erase_eq_of_notMem z]; omega)
  obtain ⟨b,r⟩ := Finset.mem_erase.mp p
  obtain ⟨d,q,ax,j,k⟩ := s.switch_at (.inr ⟨r,z⟩) nt out mi
  exact ⟨d,q,ax,(k g g₀ tg).trans (Equiv.swap_apply_of_ne_of_ne (mi g₀ tg) b.symm),a,r,j⟩

theorem no_free (s : G.FanPalette e c x y A B L) (h : 2 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (ga : c g ∈ A)
    (mi : G.Missing (apartEdge e) c t i) (qi : i ∈ A ∪ B) : False := by
  have ix : G.Inc f x := by simp [Inc,xf]
  have it : G.Inc g t := by simp [Inc,tg]
  obtain ⟨_,h₁,ax,eq,a,r,m⟩ := s.into_free h nt out mg it mi qi
  obtain ⟨d,h₂,bx,l,re⟩ := h₁.switch_at (.inl ⟨r,fb⟩) nt out m
  have u := (bx f mf ix).trans (ax f mf ix)
  have n : c g ≠ c f := fun e => s.disjoint (e ▸ ga) fb
  have q : d g = c g := by
    rw [re g mg it,Equiv.swap_apply_of_ne_of_ne (m mg it) (eq.symm ▸ n),eq]
  exact h₂.short mf xf mg tg nt out (by rwa [u]) (by rwa [q]) (by rwa [u])

theorem path (s : G.FanPalette e c x y A B L) (h : 2 ≤ A.card)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (gc : c g ∈ A ∪ B)
    (mi : G.Missing (apartEdge e) c t i) (qi : i ∈ A ∪ B) : False := by
  rcases Finset.mem_union.mp gc with ga|gb
  · exact s.no_free h mf xf mg tg nt out fb ga mi qi
  have ix : G.Inc f x := by simp [Inc,xf]
  have it : G.Inc g t := by simp [Inc,tg]
  obtain ⟨_,h₁,ax,eq,a,r,m⟩ := s.into_free h nt out mg it mi qi
  obtain ⟨d,h₂,bx,l,re⟩ := h₁.switch_at (.inl ⟨r,gb⟩) nt out m
  have u := (bx f mf ix).trans (ax f mf ix)
  have q : d g = a := by rw [re g mg it,eq,Equiv.swap_apply_right]
  exact h₂.no_free h mf xf mg tg nt out (by rwa [u]) (by rwa [q]) l
    (Finset.mem_union_right _ gb)

end FanPalette

end Xu.UGraph
