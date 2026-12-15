import XuGraph.Chapter06.PivotArm

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k m : ℕ} {x y z v w u t : V} {e f g r : E} {c : E → Fin k}
  {A B D : Finset (Fin k)} {L : Set V} {i j a b : Fin k}

open Alternation
variable {q z₀ z₁ : V} {d : E → Fin k} {p : G.Walk z₀ z₁}

namespace FanPalette

theorem edit [Finite E] (s : G.FanPalette e c x y A B L)
    (fa : a ∈ A) (ib : i ∈ B) (nt : t ≠ x) (mt : t ∉ L)
    (m : G.Missing (apartEdge e) c t a ∨ G.Missing (apartEdge e) c t i) :
    ∃ d, G.FanPalette e d x y A B L ∧
      (∀ f ∈ apartEdge e, G.Inc f x → d f = c f) ∧
      (∀ f, c f ≠ a → c f ≠ i → d f = c f) ∧
      (∀ v j, j ≠ a → j ≠ i → G.Missing (apartEdge e) c v j → G.Missing (apartEdge e) d v j) ∧
      (∀ g ∈ apartEdge e, G.Inc g t → d g = Equiv.swap a i (c g)) ∧
      (∀ b, G.Missing (apartEdge e) c t b → G.Missing (apartEdge e) d t (Equiv.swap a i b)) := by
  have ai : a ≠ i := by rintro rfl; exact s.disjoint fa ib
  obtain ⟨_,_,p,q,h⟩ := (s.obstacle.proper.thin ai).through s.obstacle.loops x
  have l := s.other_end fa ib h q nt mt m
  refine ⟨_,s.away fa h q,fun _ u z => (BiTrail.outside h u z).trans (if_pos q),
    fun _ b v => stationary _ _ b v,?_,fun _ u z => (BiTrail.outside h u z).trans (if_neg l),?_⟩
  · intro v j ja ji m
    simpa only [Equiv.swap_apply_of_ne_of_ne ja ji,ite_self] using BiTrail.omitted h m
  intro b mb
  simpa only [if_neg l] using BiTrail.omitted h mb

theorem except_one (h : k ≤ D.card + 1) (z : i ∉ D)
    (m : G.Missing (apartEdge e) c t j) (mg : g ∈ apartEdge e) (tg : G.Inc g t)
    (gi : c g = i) : j ∈ D :=
  rest_one h z fun q => m mg tg (gi.trans q.symm)

theorem offA (z : i ∉ A ∪ B) (ha : a ∈ A) : i ≠ a :=
  fun n => z (mem_union_left _ (n.symm ▸ ha))

theorem offB (z : i ∉ A ∪ B) (ib : b ∈ B) : i ≠ b :=
  fun n => z (mem_union_right _ (n.symm ▸ ib))

variable [Fintype E] [DecidableEq V] {l : E}

theorem align_first (s : G.FanPalette e c x y A B {y}) (ha : 2 ≤ A.card)
    (o : Arm G e f g x v t {y}) (d : Arm G e r l x u w {y})
    (fb : c f ∈ B) (gc : c g ∉ A ∪ B) (eq : c r = c g)
    (h : k ≤ (A ∪ B).card + 1) (p : G.degree w + 2 ≤ k) :
    ∃ c', G.FanPalette e c' x y A B {y} ∧ c' f ∈ B ∧ c' g ∉ A ∪ B ∧ c' r = c' g ∧ c' l ∈ A := by
  have ru : G.Inc r u := by simp [Inc,d.start]
  have lu : G.Inc l u := by simp [Inc,d.finish]
  have ng : c l ≠ c g := by
    intro h
    have lr := s.obstacle.proper d.second d.first lu ru (h.trans eq.symm)
    have uw := s.obstacle.loops.ne (show G.Adj u w from ⟨l,d.finish⟩)
    have rw := d.tip
    rw [lr] at rw
    simp [Inc,d.start,d.outer,uw.symm] at rw
  rcases mem_union.mp (rest_one h gc ng) with la|lb
  · exact ⟨c,s,fb,gc,eq,la⟩
  have count := missing_degree s.obstacle.loops (apartEdge e) c w
  obtain ⟨i,mi,ig⟩ := fresh_one (by omega : 2 ≤ (G.omittedColors (apartEdge e) c w).card) (c g)
  have mw := mem_omittedColors.mp mi
  obtain ⟨c₁,a,h₁,fa,ne,ma,k₁,m₁,_⟩ := s.bring ha d.outer d.notMem mw
    (rest_one h gc ig) (mw d.second d.tip).symm
  obtain ⟨c₂,h₂,k₂,m₂,_,j₂,_⟩ := h₁.edit fa lb d.outer d.notMem (.inl ma)
  have q := m₁ g (.inl gc)
  have z : c₂ g = c g := (m₂ g (q.symm ▸ offA gc fa) (q.symm ▸ offB gc lb)).trans q
  refine ⟨c₂,h₂,by rwa [k₂ f o.first o.root,k₁ f o.first o.root],by rwa [z],
    by rwa [z,k₂ r d.first d.root,k₁ r d.first d.root],?_⟩
  rw [j₂ l d.second d.tip,m₁ l (.inr rfl),Equiv.swap_apply_right]
  exact fa

theorem align_second (s : G.FanPalette e c x y A B {y}) (ha : 2 ≤ A.card)
    (o : Arm G e f g x v t {y}) (d : Arm G e r l x u w {y})
    (fb : c f ∈ B) (gc : c g ∉ A ∪ B) (eq : c r = c g) (la : c l ∈ A)
    (h : k ≤ (A ∪ B).card + 1) (p : G.degree t + 2 ≤ k) :
    ∃ c', G.FanPalette e c' x y A B {y} ∧ c' f ∈ B ∧ c' g ∉ A ∪ B ∧ c' r = c' g ∧ c' l ∈ A ∧
      G.Missing (apartEdge e) c' t (c' f) := by
  have count := missing_degree s.obstacle.loops (apartEdge e) c t
  obtain ⟨i,mi,il⟩ := fresh_one (by omega : 2 ≤ (G.omittedColors (apartEdge e) c t).card) (c l)
  have mt := mem_omittedColors.mp mi
  obtain ⟨c₁,a,h₁,fa,ne,ma,k₁,m₁,_⟩ := s.bring ha o.outer o.notMem mt
    (except_one h gc mt o.second o.tip rfl) il
  obtain ⟨c₂,h₂,k₂,m₂,_,_,j₂⟩ := h₁.edit fa fb o.outer o.notMem (.inl ma)
  have q := m₁ g (.inl gc)
  have f' := (k₂ f o.first o.root).trans (k₁ f o.first o.root)
  have z : c₂ g = c g := (m₂ g (q.symm ▸ offA gc fa) (q.symm ▸ offB gc fb)).trans q
  refine ⟨c₂,h₂,by rwa [f'],by rwa [z],by rwa [z,k₂ r d.first d.root,k₁ r d.first d.root],?_,?_⟩
  · have u := m₁ l (.inr rfl)
    have n : c l ≠ c f := by intro i; exact s.disjoint la (i.symm ▸ fb)
    rwa [m₂ l (u.symm ▸ ne.symm) (u.symm ▸ n),u]
  have j := j₂ _ ma
  rw [Equiv.swap_apply_left] at j
  rwa [f']

end FanPalette

end Xu.UGraph
