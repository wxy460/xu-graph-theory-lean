import XuGraph.Chapter05.OddComponents
import XuGraph.Chapter04.Whitney
import XuGraph.Chapter02.CutSize

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S C D : Set V} {e : E} {k : ℕ}

theorem PartAfter.across (p : G.PartAfter S C) (m : e ∈ G.cut C) :
    ∃ x ∈ C, ∃ y ∈ S, G.ends e = s(x,y) := by
  obtain ⟨x,i,y,j,w⟩ := m
  exact ⟨x,i,y,Classical.byContradiction (fun h => j (p.closed _ i _ h ⟨e,w⟩)),w⟩

variable [Fintype E]

theorem PartAfter.cut_subset (p : G.PartAfter S C) : G.cutFin C ⊆ G.cutFin S := by
  intro e m
  obtain ⟨x,i,y,j,w⟩ := p.across (G.mem_cutFin.mp m)
  exact G.mem_cutFin.mpr ⟨y,j,x,p.outside _ i,w.trans (Sym2.eq_swap)⟩

theorem PartAfter.cut_disjoint (p : G.PartAfter S C) (q : G.PartAfter S D)
    (h : C ≠ D) : Disjoint (G.cutFin C) (G.cutFin D) := by
  refine Finset.disjoint_left.mpr fun e i j => ?_
  obtain ⟨x,u,y,v,w⟩ := p.across (G.mem_cutFin.mp i)
  have m := (G.sides w).mp (G.mem_cutFin.mp j)
  exact m (iff_of_false (disjoint_left.mp (p.disjoint q h) u) (fun r => q.outside _ r v))

variable [Fintype V] [DecidableEq V]

theorem regular_cut (r : G.Regular k) (C : Set V) :
    ∃ j, C.ncard * k = (G.cutFin C).card + 2*j := by
  classical
  refine ⟨(G.internalEdges C.toFinset).card,?_⟩
  have v := G.cut_degree_sum C.toFinset
  unfold Regular at r
  simpa only [r,Finset.sum_const,nsmul_eq_mul,Set.toFinset_card,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,Set.coe_toFinset] using v

theorem odd_cut_bound (r : G.Regular k) (a : Even G.order)
    (c : G.KEdgeConnected (k-1)) (m : C ∈ G.oddParts S) :
    k ≤ (G.cutFin C).card := by
  have n : Cᶜ.Nonempty := by
    by_contra z
    have f : C = univ := eq_univ_of_forall fun x => Classical.byContradiction fun i => z ⟨x,i⟩
    have o := m.2
    rw [f,ncard_univ,Nat.card_eq_fintype_card] at o
    obtain ⟨i,u⟩ := o
    obtain ⟨j,v⟩ := a
    unfold order at v
    omega
  have l : k-1 ≤ (G.cutFin C).card := le_trans c (Nat.sInf_le ⟨C,m.1.ne,n,rfl⟩)
  obtain ⟨j,g⟩ := regular_cut r C
  obtain ⟨i,t⟩ := m.2
  rw [t,add_mul,one_mul,mul_assoc] at g
  omega

theorem regular_tutte (r : G.Regular k) (h : 0 < k) (a : Even G.order)
    (c : G.KEdgeConnected (k-1)) : G.TutteCondition := by
  classical
  intro S
  rw [odd_count_eq]
  let L := (G.oddParts S).toFinset
  have m (C : Set V) (i : C ∈ L) : C ∈ G.oddParts S := mem_toFinset.mp i
  have sub : L.biUnion G.cutFin ⊆ G.cutFin S := by
    intro e i
    obtain ⟨C,j,b⟩ := Finset.mem_biUnion.mp i
    exact (m _ j).1.cut_subset b
  have pair : (L : Set (Set V)).PairwiseDisjoint G.cutFin :=
    fun _ i _ j d => (m _ i).1.cut_disjoint (m _ j).1 d
  have u := Finset.card_le_card sub
  rw [Finset.card_biUnion pair] at u
  have b := (Finset.card_nsmul_le_sum L (fun C => (G.cutFin C).card) k
    (fun _ i => odd_cut_bound r a c (m _ i))).trans u
  rw [nsmul_eq_mul,show L.card = (G.oddParts S).ncard by
    unfold L; rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]] at b
  obtain ⟨j,g⟩ := regular_cut r S
  exact Nat.le_of_mul_le_mul_right (b.trans ((Nat.le_add_right _ _).trans_eq g.symm)) h

theorem regular_matching (l : G.Loopless) (r : G.Regular k) (h : 0 < k) (a : Even G.order)
    (c : G.KEdgeConnected (k-1)) : ∃ M, G.PerfectMatching M :=
  (tutte l).mpr (regular_tutte r h a c)

theorem petersen_matching (l : G.Loopless) (r : G.Cubic) (c : G.KEdgeConnected 2) :
    ∃ M, G.PerfectMatching M :=
  regular_matching l r (by decide) (G.odd_regular_even_order (by decide : Odd 3) r) c

end
end Xu.UGraph
