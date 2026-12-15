import XuGraph.Chapter06.FanPath

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {u v w t : V} {g : E} {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}
  {d : E → Fin k} {p : G.Walk u w}

namespace FanPalette
theorem hold_other
    (q : ∀ g ∈ apartEdge e, G.Inc g t → d g = Equiv.swap a b (c g))
    (m : G.Missing (apartEdge e) c t i) (n : i ≠ a) (u : i ≠ b) :
    G.Missing (apartEdge e) d t i := by
  intro g b' v h
  apply m b' v
  apply (Equiv.swap a b).injective
  rw [← q g b' v, h, Equiv.swap_apply_of_ne_of_ne n u]

variable [Finite E]

theorem end_pair (s : G.FanPalette e c x y A B L)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (gb : c g ∈ B)
    (aa : a ∈ A) (ma : G.Missing (apartEdge e) c t a)
    (bi : i ∈ B) (mi : G.Missing (apartEdge e) c t i) : False := by
  have ix : G.Inc f x := by simp [Inc,xf]
  have it : G.Inc g t := by simp [Inc,tg]
  have nz : c g ≠ c f := by
    intro eq
    have d : g = f := s.obstacle.proper mg mf
      (show G.Inc g v by simp [Inc,tg]) (show G.Inc f v by simp [Inc,xf]) eq
    have r : G.Inc f t := d ▸ it
    rw [Inc,xf,Sym2.mem_iff] at r
    exact s.obstacle.loops.ne (show G.Adj v t from ⟨g,tg⟩) ((r.resolve_left nt).symm)
  by_cases e₀ : i = c f
  · subst i
    obtain ⟨d,h,p,_,r⟩ := s.switch_at (.inl ⟨aa,gb⟩) nt out ma
    have u := p f mf ix
    have j : d g = a := by rw [r g mg it,Equiv.swap_apply_right]
    have n : c f ≠ a := fun z => s.disjoint (z.symm ▸ aa) fb
    exact h.short mf xf mg tg nt out (by rwa [u]) (by rwa [j])
      (by rw [u]; exact hold_other r mi n nz.symm)
  obtain ⟨_,h₁,p₁,m₁,r₁⟩ := s.switch_at (.inl ⟨aa,fb⟩) nt out ma
  have ia : i ≠ a := by rintro rfl; exact s.disjoint aa bi
  have fa : c f ≠ a := fun z => s.disjoint (z.symm ▸ aa) fb
  have ga : c g ≠ a := ma mg it
  have mg₁ := (r₁ g mg it).trans (Equiv.swap_apply_of_ne_of_ne ga nz)
  obtain ⟨_,h₂,p₂,m₂,r₂⟩ :=
    h₁.switch_at (.inr ⟨aa,bi⟩) nt out (hold_other r₁ mi ia e₀)
  have mg₂ := (r₂ g mg it).trans (by
    rw [mg₁,Equiv.swap_apply_of_ne_of_ne (mi mg it) ga] : Equiv.swap i a _ = c g)
  have fm := hold_other r₂ m₁ (Ne.symm e₀) fa
  obtain ⟨d,h₃,p₃,_,r₃⟩ := h₂.switch_at (.inl ⟨aa,gb⟩) nt out m₂
  have u := (p₃ f mf ix).trans ((p₂ f mf ix).trans (p₁ f mf ix))
  have j : d g = a := by rw [r₃ g mg it,mg₂,Equiv.swap_apply_right]
  exact h₃.short mf xf mg tg nt out (by rwa [u]) (by rwa [j])
    (by rw [u]; exact hold_other r₃ fm fa nz.symm)

theorem free_pair (s : G.FanPalette e c x y A B L)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (ga : c g ∈ A)
    (hi : i ∈ B) (mi : G.Missing (apartEdge e) c t i)
    (hj : j ∈ B) (mj : G.Missing (apartEdge e) c t j) (n : j ≠ i) : False := by
  have it : G.Inc g t := by simp [Inc,tg]
  obtain ⟨d,q,r,m,w⟩ := s.switch_at (.inr ⟨ga,hi⟩) nt out mi
  have u := r f mf (by simp [Inc,xf])
  have z : d g = i := by rw [w g mg it,Equiv.swap_apply_right]
  exact q.end_pair mf xf mg tg nt out (by rwa [u]) (by rwa [z]) ga m hj
    (hold_other w mj n (mj mg it).symm)

theorem pair_path (s : G.FanPalette e c x y A B L) (ha : A.Nonempty)
    (mf : f ∈ apartEdge e) (xf : G.ends f = s(x,v))
    (mg : g ∈ apartEdge e) (tg : G.ends g = s(v,t))
    (nt : t ≠ x) (out : t ∉ L) (fb : c f ∈ B) (gc : c g ∈ A ∪ B)
    (hi : i ∈ A ∪ B) (mi : G.Missing (apartEdge e) c t i)
    (hj : j ∈ A ∪ B) (mj : G.Missing (apartEdge e) c t j) (n : j ≠ i) : False := by
  by_cases h : 2 ≤ A.card
  · exact s.path h mf xf mg tg nt out fb gc mi hi
  have one : ∀ ⦃a b⦄, a ∈ A → b ∈ A → a = b := by
    intro a b p q
    exact Finset.card_le_one.mp (by omega : A.card ≤ 1) a p b q
  have it : G.Inc g t := by simp [Inc,tg]
  rcases Finset.mem_union.mp gc with ga|gb
  · exact s.free_pair mf xf mg tg nt out fb ga
      ((Finset.mem_union.mp hi).resolve_left fun l => mi mg it (one ga l)) mi
      ((Finset.mem_union.mp hj).resolve_left fun l => mj mg it (one ga l)) mj n
  rcases Finset.mem_union.mp hi with r|r
  · exact s.end_pair mf xf mg tg nt out fb gb r mi
      ((Finset.mem_union.mp hj).resolve_left fun l => n (one l r)) mj
  rcases Finset.mem_union.mp hj with u|u
  · exact s.end_pair mf xf mg tg nt out fb gb u mj r mi
  obtain ⟨a,z⟩ := ha
  obtain ⟨d,q,p,m,w⟩ := s.switch_at (.inr ⟨z,r⟩) nt out mi
  have e₁ := p f mf (by simp [Inc,xf])
  have e₂ : d g = c g := (w g mg it).trans
    (Equiv.swap_apply_of_ne_of_ne (mi mg it) fun g => s.disjoint (g.symm ▸ z) gb)
  exact q.end_pair mf xf mg tg nt out (by rwa [e₁]) (by rwa [e₂]) z m u
    (hold_other w mj n (by rintro rfl; exact s.disjoint z u))

end FanPalette

end Xu.UGraph
