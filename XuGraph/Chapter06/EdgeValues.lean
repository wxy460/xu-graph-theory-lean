import XuGraph.Chapter06.EdgeRegular
import XuGraph.Chapter06.ColorFigures
import XuGraph.Chapter05.RoundRobin
import XuGraph.Chapter01.LineCycle

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

def pairSum {A : Type*} [AddCommMonoid A] (f : V → A) (G : UGraph V E) (e : E) : A :=
  Sym2.lift ⟨fun x y => f x + f y,fun _ _ => add_comm ..⟩ (G.ends e)

theorem sum_at {A : Type*} [AddCommMonoid A] (f : V → A) (h : G.ends e = s(x,y)) :
    G.pairSum f e = f x + f y := by rw [pairSum,h]; rfl

theorem Simple.sum_coloring {A : Type*} [AddCancelCommMonoid A] (s : G.Simple)
    (i : V ↪ A) (j : A ↪ Fin k) : G.EdgeColoring k (j ∘ G.pairSum i) := by
  rintro e f ⟨d,x,u,v⟩ z
  obtain ⟨y,p⟩ := Sym2.mem_iff_exists.mp u
  obtain ⟨w,q⟩ := Sym2.mem_iff_exists.mp v
  have a := j.injective z
  rw [sum_at i p,sum_at i q] at a
  have t := i.injective (add_left_cancel a)
  exact d (s.2 (by rw [p,q,t]))

variable [Fintype V] [Fintype E]

theorem Simple.edge_order (s : G.Simple) : G.chiEdge ≤ G.order := by
  letI := G.vertices
  letI : NeZero G.order := ⟨Fintype.card_pos.ne'⟩
  let u : ZMod G.order ≃ Fin G.order := Fintype.equivFinOfCardEq (ZMod.card _)
  exact chiEdge_le.mpr ⟨_,s.sum_coloring ((Fintype.equivFin V).trans u.symm).toEmbedding
    u.toEmbedding⟩

variable [DecidableEq V]

theorem Complete.edge_even (s : G.Complete) (o : Even G.order) : G.ClassOne := by
  obtain ⟨n,l⟩ := o
  have r : G.order = 2*n := by omega
  have a : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  obtain ⟨f,h⟩ := RoundRobin.complete s (by omega) r
  letI : NeZero (2*n-1) := ⟨by omega⟩
  let u : ZMod (2*n-1) ≃ Fin G.maxDegree :=
    Fintype.equivFinOfCardEq ((ZMod.card _).trans (by rw [G.regular_max (G.complete_degree s),r]))
  exact ⟨s.1,(chiEdge_le.mpr ⟨_,h.edge u.toEmbedding⟩).antisymm
    (Loopless.edge_lower (G := G) s.1.1)⟩

theorem Complete.edge_odd (s : G.Complete) (o : Odd G.order) (p : 2 ≤ G.order) :
    G.ClassTwo := by
  have r : G.Regular (G.order-1) := G.complete_degree s
  have b := r.odd_edges s.1.1 (by omega) o
  have up := Simple.edge_order s.1
  refine ⟨s.1,?_⟩
  rw [G.regular_max r]
  omega

theorem Complete.indices (s : G.Complete) (p : 2 ≤ G.order) :
    (Even G.order → G.chiEdge = G.order-1) ∧ (Odd G.order → G.chiEdge = G.order) := by
  have t := G.regular_max (G.complete_degree s)
  exact ⟨fun o => (s.edge_even o).2.trans t,fun o => (s.edge_odd o p).2.trans (by omega)⟩

theorem two_regular_index (s : G.Simple) (t : G.Regular 2) : G.chiEdge = G.chi := by
  obtain ⟨u⟩ := G.line_iso_of_regular s t
  have a : ∀ k, G.EdgeColorable k ↔ G.Colorable k := by
    intro k
    constructor
    · rintro ⟨c,h⟩
      exact ⟨c ∘ u,fun x y g => h _ _ (u.map_rel_iff.mpr g)⟩
    rintro ⟨c,h⟩
    exact ⟨c ∘ u.symm,fun e f g => h _ _ (u.symm.map_rel_iff.mpr g)⟩
  simp only [chiEdge,chi,a]

theorem CycleGraph.indices (t : G.CycleGraph) (s : G.Simple) :
    (Even G.order → G.chiEdge = 2 ∧ G.ClassOne) ∧
    (Odd G.order → G.chiEdge = 3 ∧ G.ClassTwo) := by
  have l := two_regular_index s t.2
  have m := G.regular_max t.2
  constructor
  · intro o
    have z := l.trans (t.even s o).unique
    exact ⟨z,s,z.trans m.symm⟩
  intro o
  have z := l.trans (t.three s o).unique
  exact ⟨z,s,by rw [m,z]⟩

end Xu.UGraph
