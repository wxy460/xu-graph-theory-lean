import XuGraph.Chapter06.EdgeExchange
import XuGraph.Chapter06.EdgeRegular

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}

def UniqueEdgeColorable (G : UGraph V E) (k : ℕ) :=
  G.EdgeColorable k ∧ ∀ c d, G.EdgeColoring k c → G.EdgeColoring k d →
    ∃ σ : Equiv.Perm (Fin k), ∀ e, d e = σ (c e)

variable [Fintype E] [DecidableEq V]

theorem BiTrail.spans (r : G.Regular k) (l : G.Loopless) (t : G.UniqueEdgeColorable k)
    (h : G.EdgeColoring k c) (d : i ≠ j) (w : Whole G (twoEdgeColors univ c i j) p) :
    ∀ v, v ∈ p.vertices := by
  have m := BiTrail.exchange w (edge_proper_univ.mpr h)
  obtain ⟨σ,s⟩ := t.2 _ _ h (edge_proper_univ.mp m)
  have q (v : V) : σ i = if v ∈ p.vertices then j else i := by
    obtain ⟨e,⟨z,u⟩,_⟩ := EdgeColoring.full h l (r v) i
    rw [← z,← s,BiTrail.local_switch w trivial u,z]
    split <;> simp
  have u := q a
  rw [if_pos p.start_mem] at u
  intro v
  by_contra no
  exact d ((if_neg no).symm.trans ((q v).symm.trans u))

theorem BiTrail.cycle (r : G.Regular k) (l : G.Loopless)
    (h : G.EdgeColoring k c) (d : i ≠ j) (w : Whole G (twoEdgeColors univ c i j) p) :
    ∃ t : a = b, (t ▸ p : G.Walk b b).IsCycle := by
  have s := (edge_proper_univ.mpr h).thin d
  obtain ⟨e,⟨u,he⟩,_⟩ := EdgeColoring.full h l (r a) i
  obtain ⟨f,⟨v,hf⟩,_⟩ := EdgeColoring.full h l (r a) j
  have me := w.2.2 _ p.start_mem e ⟨trivial,.inl u⟩ he
  have mf := w.2.2 _ p.start_mem f ⟨trivial,.inr v⟩ hf
  have t : a = b := by
    by_contra n
    have two : 1 < (incidences G p.edgeSupport a).ncard :=
      one_lt_ncard_iff_nontrivial.mpr
        ⟨e,⟨me,he⟩,f,⟨mf,hf⟩,fun z => d (u.symm.trans ((congrArg c z).trans v))⟩
    have count := trail_counts w.1 l a
    have le := s.bound w.2.1 a
    simp [Ne.symm n] at count
    omega
  subst b
  exact ⟨rfl,List.length_pos_of_mem me,s.nodup l w.1 w.2.1,w.1⟩

theorem UniqueEdgeColorable.hamilton (r : G.Regular k) (l : G.Loopless)
    (m : 2 ≤ k) (u : G.UniqueEdgeColorable k) : G.Hamiltonian := by
  obtain ⟨c,h⟩ := u.1
  obtain ⟨v⟩ := G.vertices
  have d : (⟨0,by omega⟩ : Fin k) ≠ ⟨1,by omega⟩ := by simp
  obtain ⟨a,b,p,_,w⟩ := ((edge_proper_univ.mpr h).thin d).through l v
  obtain ⟨rfl,t⟩ := BiTrail.cycle r l h d w
  exact ⟨a,p,t,BiTrail.spans r l u h d w⟩

theorem unique_three_hamilton (r : G.Regular 3) (l : G.Loopless)
    (u : G.UniqueEdgeColorable 3) : G.Hamiltonian :=
  u.hamilton r l (by decide)

end Xu.UGraph
