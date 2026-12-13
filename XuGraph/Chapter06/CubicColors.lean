import XuGraph.Chapter06.EdgeValues
import XuGraph.Chapter03.HamiltonPiece
import XuGraph.Chapter01.HamiltonParts

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open Finset
variable [Fintype V] {C : Finset E}

theorem HamiltonEdges.regular [DecidableEq V] (h : G.HamiltonEdges C) : (G.onEdges C).Regular 2 := by
  obtain ⟨⟨x,p,t,u⟩,a⟩ := h
  have b : C = p.edges.toFinset := by ext i;rw [List.mem_toFinset,u]
  rw [b,List.toFinset_card_of_nodup t.2.2] at a
  rw [b]
  exact G.hamilton_regular_subgraph (Chain.HamiltonCycle.of_length t a)

theorem HamiltonEdges.two (h : G.HamiltonEdges C) (a : Even G.order) :
    (G.onEdges C).Bipartite := by
  let H := G.onEdges C
  have v : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  have u : H.size = H.order := by rw [size,Fintype.card_coe,h.2]; rfl
  have z : Chain.CycleEdges H.step Finset.univ := by
    obtain ⟨s,t,m⟩ := hamilton_edges_iff.mp h.spans
    rwa [eq_univ_of_card s (m.trans u.symm)] at t
  refine H.bipartite_iff_no_odd.mpr ⟨Fintype.one_lt_card_iff_nontrivial.mp ?_,?_⟩
  · obtain ⟨i,t⟩ := a
    change 1 < G.order
    omega
  rintro ⟨x,p,t,o⟩
  have b : p.edges.toFinset = Finset.univ := H.cycle_subset_eq (C := Finset.univ) (T := p.edges.toFinset) z (Finset.subset_univ _)
    ⟨x,p,t,fun _ => List.mem_toFinset⟩
  have m : p.length = G.order := by
    rw [Chain.length,← List.toFinset_card_of_nodup t.2.2,b,card_univ]
    exact u
  exact Nat.not_odd_iff_even.mpr a (m ▸ o)

variable [Fintype E] [DecidableEq V]

theorem cubic_remainder (r : G.Regular 3) (l : G.Loopless) (h : G.HamiltonEdges C) :
    G.PerfectMatching ↑Cᶜ := by
  apply (one_factor l).mp
  intro x
  have m : G.degreeOn C x + G.degreeOn Cᶜ x = G.degree x :=
    sum_add_sum_compl C (fun e => multiplicity x (G.ends e))
  rw [(factor_iff.mpr h.regular) x,r x] at m
  omega

theorem cubic_coloring (r : G.Regular 3) (l : G.Loopless) (h : G.HamiltonEdges C) :
    ∃ f : E → Fin 3, G.EdgeColoring 3 f ∧ ∀ e, f e = 2 ↔ e ∉ C := by
  have b := h.two (G.odd_regular_even_order (by decide) r)
  have a := b.edge_koenig.trans ((G.onEdges C).regular_max h.regular)
  obtain ⟨c,p⟩ := chiEdge_le.mp a.le
  have t := cubic_remainder r l h
  let f := fun e : E => if he : e ∈ C then (c ⟨e,he⟩).castSucc else (2 : Fin 3)
  have d (e : E) : f e = 2 ↔ e ∉ C := by
    unfold f
    split_ifs with i
    · exact iff_of_false (Fin.castSucc_ne_last _) (not_not.mpr i)
    exact iff_of_true rfl i
  refine ⟨f,?_,d⟩
  rintro e g ⟨n,x,u,v⟩ q
  by_cases i : e ∈ C
  · have j : g ∈ C := by_contra fun k => (d e).mp (q.trans ((d g).mpr k)) i
    rw [show f e = _ from dif_pos i,show f g = _ from dif_pos j] at q
    exact p ⟨e,i⟩ ⟨g,j⟩ ⟨fun w => n (congrArg Subtype.val w),x,u,v⟩ (Fin.castSucc_injective _ q)
  have j := (d g).mp (q.symm.trans ((d e).mpr i))
  exact n (t.1.free (mem_compl.mpr i) (mem_compl.mpr j) u v)

theorem cubic_hamilton (r : G.Regular 3) (l : G.Loopless) (t : G.Hamiltonian) :
    G.chiEdge = 3 := by
  obtain ⟨_,w⟩ := hamilton_edges_iff.mp t
  obtain ⟨c,p,_⟩ := cubic_coloring r l w
  exact le_antisymm (chiEdge_le.mpr ⟨c,p⟩) ((G.regular_max r).symm.le.trans l.edge_lower)

theorem cubic_hamilton_first (r : G.Regular 3) (s : G.Simple) (t : G.Hamiltonian) :
    G.ClassOne :=
  ⟨s,(cubic_hamilton r s.1 t).trans (G.regular_max r).symm⟩

end Xu.UGraph
