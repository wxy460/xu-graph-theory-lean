import XuGraph.Chapter03.PullDrawing
import XuGraph.Chapter03.PlaneExamples

namespace Xu.UGraph
universe u v
variable {V : Type u} {E F : Type v} {G : UGraph V E} {H : UGraph V F}

theorem Spans.straight (s : G.Spans H) (p : H.StraightPlanar) : G.StraightPlanar := by
  obtain ⟨j,t⟩ := s
  obtain ⟨R,r⟩ := p
  have k : G = ⟨H.vertices,fun e => H.ends (j e)⟩ := UGraph.ext (funext fun e => (t e).symm)
  rw [k]
  exact ⟨R.restrictEdges j,fun e => r (j e)⟩

theorem distinct_adj (s : G.Simple) {x y : V} (a : G.Adj x y) : x ≠ y := by
  obtain ⟨e,k⟩ := a
  exact fun t => s.1 e (by rw [Loop,k,Sym2.mk_isDiag_iff];exact t)

theorem move_two {W : Type*} (f : V ≃ W) {a b : V} {x y : W} (ab : a ≠ b) (xy : x ≠ y) :
    ∃ g : V ≃ W, g a = x ∧ g b = y := by
  classical
  let h := f.trans (Equiv.swap (f a) x)
  have k : h a = x := Equiv.swap_apply_left _ _
  have l : x ≠ h b := k ▸ h.injective.ne ab
  exact ⟨h.trans (Equiv.swap (h b) y),by simp only [Equiv.trans_apply,k,Equiv.swap_apply_of_ne_of_ne l xy],
    Equiv.swap_apply_left _ _⟩

variable [Fintype V]

theorem straight_four (s : G.Simple) (n : G.order ≤ 4) : G.StraightPlanar := by
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin 4) by rwa [Fintype.card_fin])
  have a : ∀ x y : Fin 4, x ≠ y → (Grid.graph Grid.fig34E).Adj x.castSucc y.castSucc := by
    unfold Adj
    decide +kernel
  exact Grid.fig34Planar.2.of_adj s (φ.trans ⟨Fin.castSucc,Fin.castSucc_injective _⟩)
    (fun _ _ h => a _ _ (φ.injective.ne (distinct_adj s h)))

theorem straight_missing (s : G.Simple) (n : G.order = 5) {a b : V} (ne : a ≠ b)
    (m : ¬G.Adj a b) : G.StraightPlanar := by
  let f := Fintype.equivFinOfCardEq (show Fintype.card V = 5 from n)
  obtain ⟨g,r,t⟩ := move_two f ne (show (2 : Fin 5) ≠ 4 by decide)
  have h : ∀ x y : Fin 5, x ≠ y → s(x,y) ≠ s(2,4) → (Grid.graph Grid.fig34E).Adj x y := by
    unfold Adj
    decide +kernel
  apply Grid.fig34Planar.2.of_adj s g.toEmbedding
  intro x y axy
  refine h _ _ (g.injective.ne (distinct_adj s axy)) ?_
  intro u
  have v : s(x,y) = s(a,b) := Sym2.map.injective g.injective (by rw [Sym2.map_mk,Sym2.map_mk,r,t];exact u)
  obtain ⟨e,q⟩ := axy
  exact m ⟨e,q.trans v⟩

variable [Fintype E]

theorem straight_five (s : G.Simple) (p : G.Planar) (n : G.order ≤ 5) : G.StraightPlanar := by
  rcases n.eq_or_lt with e|l
  · have h : ¬∀ x y, x ≠ y → G.Adj x y :=
      fun k => nonplanar_complete_five ⟨s,k⟩ e p
    push Not at h
    obtain ⟨x,y,d,m⟩ := h
    exact straight_missing s e d m
  exact straight_four s (by omega)

def Fary (G : UGraph V E) := G.Simple → G.Planar → G.StraightPlanar

theorem fary_reduction (h : ∀ (F : Type v) (H : UGraph V F) [Fintype F],
    6 ≤ H.order → H.MaximalPlanar → H.StraightPlanar) : G.Fary := by
  intro s p
  rcases le_or_gt G.order 5 with n|n
  · exact straight_five s p n
  obtain ⟨_,T,H,i,t,b⟩ := (triangulates_iff s p).mpr (by omega)
  letI := Fintype.ofFinite T
  exact b.straight (h T H n t)

end Xu.UGraph
