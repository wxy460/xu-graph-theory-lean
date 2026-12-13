import XuGraph.Chapter05.KonigNetwork
import XuGraph.Chapter05.MatchingDegree

namespace Xu.UGraph.Sides
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} (B : G.Sides) [Fintype V] [Fintype E]

theorem from_edge_cut {S : Set (Node V)} (a : start ∈ S) (b : stop ∉ S)
    (p : Chain.EdgePaths B.network.step start stop (B.network.outSize S)) :
    G.matchNumber = G.coverNumber := by
  cases isEmpty_or_nonempty E with
  | inl l => exact G.empty_numbers.1.trans G.empty_numbers.2.symm
  | inr l =>
    obtain ⟨M,m,h⟩ := B.paths_to_matching p
    have t := B.covers a b
    have k := le_antisymm (m.weak t) ((B.cover_bound S).trans_eq h.symm)
    have c := t.cover B.no_loops
    have j := (ncard_pos (Set.toFinite _)).mpr c.2.2.1
    rw [← k] at j
    have w := m.matching B.no_loops ((ncard_pos (Set.toFinite _)).mp j)
    obtain ⟨u,v⟩ := optimal_pair w c k
    exact u.number.trans (k.trans v.number.symm)

theorem konig_from_edge_menger
    (e : Chain.eta B.network.step start stop = B.network.localEdge start stop) :
    G.matchNumber = G.coverNumber := by
  let S : Set (Node V) := {start}
  have a : start ∈ S := rfl
  have b : stop ∉ S := by simp [S,start,stop]
  have h : ∃ T, start ∈ T ∧ stop ∉ T ∧ B.network.outSize T = B.network.localEdge start stop :=
    Nat.sInf_mem (s := {k | ∃ T, start ∈ T ∧ stop ∉ T ∧ B.network.outSize T = k})
      ⟨_,S,a,b,rfl⟩
  obtain ⟨T,i,j,k⟩ := h
  apply B.from_edge_cut i j
  rw [k,← e]
  exact Nat.sSup_mem (s := {u | Chain.EdgePaths B.network.step start stop u})
    ⟨0,Chain.EdgePaths.zero⟩ ⟨_,fun _ p => B.network.packing_le_out a b p⟩

include B in
theorem konig_via_edge_menger : G.matchNumber = G.coverNumber :=
  B.konig_from_edge_menger (B.network.edge_menger (by simp [start,stop]))

theorem konig_from_unit_flow
    (h : ∃ S f, B.network.LeastOut start stop S ∧
      B.network.UnitFlow start stop (B.network.outSize S) f) :
    G.matchNumber = G.coverNumber := by
  obtain ⟨S,f,m,p⟩ := h
  exact B.from_edge_cut m.1 m.2.1 (B.network.unit_paths (by simp [start,stop]) p)

include B in
theorem konig_via_flow : G.matchNumber = G.coverNumber :=
  B.konig_from_unit_flow (B.network.unit_solution (by simp [start,stop]))

end Xu.UGraph.Sides
