import XuGraph.Chapter03.MaximalPlanar
import XuGraph.Chapter03.EdgeCurvature

namespace Xu.UGraph
universe u v
variable {V : Type u} {E F : Type v} {G : UGraph V E} {H : UGraph V F}

def Spans (G : UGraph V E) (H : UGraph V F) :=
  ∃ j : E ↪ F, ∀ e, H.ends (j e) = G.ends e

theorem Spans.planar (s : G.Spans H) (p : H.Planar) : G.Planar := by
  obtain ⟨j,t⟩ := s
  obtain ⟨R⟩ := p
  have k : G = ⟨H.vertices,fun e => H.ends (j e)⟩ := UGraph.ext (funext fun e => (t e).symm)
  rw [k]
  exact ⟨R.restrictEdges j⟩

def Triangulates [Fintype V] (G : UGraph V E) :=
  3 ≤ G.order ∧ ∃ (F : Type v) (H : UGraph V F), Finite F ∧ H.MaximalPlanar ∧ G.Spans H

theorem triangulates_aux [Fintype V] (k : ℕ) :
    ∀ {E : Type v} (G : UGraph V E) [Fintype E], G.Simple → G.Planar →
      3 ≤ G.order → 3 * G.order < G.size + 6 + k → G.Triangulates := by
  induction k with
  | zero =>
    intro E G _ s p n l
    have h := p.edges s n
    omega
  | succ k ih =>
    intro E G _ s p n l
    by_cases h : G.MaximalPlanar
    · exact ⟨n,E,G,inferInstance,h,Function.Embedding.refl _,fun _ => rfl⟩
    have a : ¬ ∀ x y, x ≠ y → ¬G.Adj x y → (G.addEdge x y).Nonplanar :=
      fun a => h ⟨s,p,a⟩
    unfold Nonplanar at a
    push Not at a
    obtain ⟨x,y,ne,m,q⟩ := a
    have d : (G.addEdge x y).size = G.size + 1 := Fintype.card_option
    have b : 3 * (G.addEdge x y).order < (G.addEdge x y).size + 6 + k := by
      change 3 * G.order < _
      omega
    obtain ⟨_,F,H,i,c,j,r⟩ := ih (G.addEdge x y) (add_simple s ne m) q n b
    exact ⟨n,F,H,i,c,⟨fun e => j (some e),
      fun _ _ z => Option.some.inj (j.injective z)⟩,fun e => r (some e)⟩

theorem triangulates_iff [Fintype V] [Fintype E] (s : G.Simple) (p : G.Planar) :
    G.Triangulates ↔ 3 ≤ G.order :=
  ⟨And.left,fun n => triangulates_aux (3*G.order+1) G s p n (by omega)⟩

theorem singleton_not_triangulated :
    singletonGraph.Simple ∧ singletonGraph.Planar ∧ ¬singletonGraph.Triangulates :=
  ⟨⟨fun e => Empty.elim e,fun e => Empty.elim e⟩,⟨singletonMap⟩,
    fun h => (by decide : ¬3 ≤ singletonGraph.order) h.1⟩

end Xu.UGraph
