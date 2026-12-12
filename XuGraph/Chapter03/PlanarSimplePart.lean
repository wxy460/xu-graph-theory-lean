import XuGraph.Chapter03.AddLoop
import Mathlib.Logic.Equiv.Option

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E F D : Type v} {G : UGraph V E} {H : UGraph V F} {K : UGraph V D}

theorem Spans.compose (a : G.Spans H) (b : H.Spans K) : G.Spans K := by
  obtain ⟨f,r⟩ := a
  obtain ⟨g,t⟩ := b
  exact ⟨f.trans g,fun e => (t _).trans (r e)⟩

theorem Spans.size [Fintype E] [Fintype F] (a : G.Spans H) : G.size ≤ H.size :=
  Fintype.card_le_of_embedding a.choose

theorem Spans.adj (a : G.Spans H) {x y : V} (m : G.Adj x y) : H.Adj x y := by
  obtain ⟨f,r⟩ := a
  obtain ⟨e,m⟩ := m
  exact ⟨f e,(r e).trans m⟩

theorem restored (G : UGraph V E) {e : E} {x y : V} (k : G.ends e = s(x,y)) :
    G.Spans ((G.deletedEdge e).addEdge x y) := by
  classical
  let φ := Equiv.optionSubtypeNe e
  refine ⟨φ.symm.toEmbedding,?_⟩
  intro i
  obtain ⟨j,rfl⟩ := φ.surjective i
  rw [Equiv.coe_toEmbedding,Equiv.symm_apply_apply]
  cases j
  · exact k.symm
  rfl

variable [Fintype V] [Fintype E]

theorem Nonplanar.smaller (p : G.Nonplanar) (s : ¬G.Simple) :
    ∃ e, (G.deletedEdge e).Nonplanar := by
  classical
  by_cases l : ∀ e, ¬G.Loop e
  · have a : ¬Function.Injective G.ends := fun r => s ⟨l,r⟩
    unfold Function.Injective at a
    push Not at a
    obtain ⟨e,d,k,n⟩ := a
    have t := (G.ends e).out_eq.symm
    refine ⟨e,fun q => p ((G.restored t).planar (q.add_parallel (fun i => l i.val) ?_))⟩
    exact ⟨⟨d,n.symm⟩,k.symm.trans t⟩
  push Not at l
  obtain ⟨e,m⟩ := l
  have k := G.at_pair e
  rw [Loop,← k,Sym2.mk_isDiag_iff] at m
  rw [m] at k
  exact ⟨e,fun q => p ((G.restored k.symm).planar (q.add_loop _))⟩

theorem nonplanar_simple_aux (n : ℕ) : ∀ {E : Type v} (G : UGraph V E) [Fintype E],
    G.size < n → G.Nonplanar →
    ∃ (F : Type v) (H : UGraph V F), Finite F ∧ H.Simple ∧ H.Spans G ∧ H.Nonplanar := by
  classical
  induction n with
  | zero => intro E G i k;exact (Nat.not_lt_zero _ k).elim
  | succ n ih =>
    intro E G _ k m
    by_cases s : G.Simple
    · exact ⟨E,G,inferInstance,s,⟨Function.Embedding.refl E,fun _ => rfl⟩,m⟩
    obtain ⟨e,p⟩ := m.smaller s
    have t : (G.deletedEdge e).size < G.size :=
      Fintype.card_subtype_lt (p := fun i => i ≠ e) (x := e) (not_not.mpr rfl)
    obtain ⟨F,H,j,q,a,b⟩ := ih _ (show (G.deletedEdge e).size < n by omega) p
    exact ⟨F,H,j,q,a.compose ⟨Function.Embedding.subtype _,fun _ => rfl⟩,b⟩

theorem Nonplanar.simple_part (p : G.Nonplanar) :
    ∃ (F : Type v) (H : UGraph V F), Finite F ∧ H.Simple ∧ H.Spans G ∧ H.Nonplanar :=
  nonplanar_simple_aux (G.size+1) G (Nat.lt_succ_self _) p

theorem planar_iff_simple_parts :
    G.Planar ↔ ∀ (F : Type v) (H : UGraph V F) [Finite F], H.Simple → H.Spans G → H.Planar := by
  refine ⟨fun p _ _ _ _ a => a.planar p,fun h => ?_⟩
  by_contra p
  obtain ⟨_,H,i,s,b,q⟩ := Nonplanar.simple_part p
  exact q (h _ H s b)

end Xu.UGraph
