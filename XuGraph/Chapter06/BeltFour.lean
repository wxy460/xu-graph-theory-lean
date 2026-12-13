import XuGraph.Chapter06.KempeCrossing

namespace Xu.UGraph
open Set Cluster
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {r a b c d : V}

theorem cross_four [Finite V] (s : G.Simple) (h : Fary.Belt G r [a,b,c,d])
    {f : V → Fin 4} (j : InjOn f {z | G.Adj r z})
    (m : c ∈ G.island (twoColors r f (f a) (f c)) a)
    (n : d ∈ G.island (twoColors r f (f b) (f d)) b) :
    (Grid.graph Grid.k5E).MinorOf G := by
  have ra := (h.mem a).mp (by simp)
  have rb := (h.mem b).mp (by simp)
  have rc := (h.mem c).mp (by simp)
  have rd := (h.mem d).mp (by simp)
  have da : G.Adj d a := h.endEdge _ _ rfl rfl
  have chain := h.chain
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at chain
  obtain ⟨ab,bc,cd⟩ := chain
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  obtain ⟨⟨u,v,w⟩,⟨p,q⟩,l,_⟩ := nd
  obtain ⟨A,ia,ta,ha⟩ := kempe_branch (distinct_adj s ra).symm v m
  obtain ⟨B,ib,tb,hb⟩ := kempe_branch (distinct_adj s rb).symm q n
  have dis : Disjoint A.carrier B.carrier := by
    apply disjoint_left.mpr
    intro z i o
    rcases (ha z i).2.2 with α|α <;> rcases (hb z o).2.2 with β|β
    · exact u (j ra rb (α.symm.trans β))
    · exact w (j ra rd (α.symm.trans β))
    · exact p (j rb rc (β.symm.trans α))
    exact l (j rc rd (α.symm.trans β))
  have offA : d ∉ A.carrier := by
    intro z
    exact (ha d z).2.2.elim (fun t => w (j ra rd t.symm)) (fun t => l (j rc rd t.symm))
  have offB : c ∉ B.carrier := by
    intro z
    exact (hb c z).2.2.elim (fun t => p (j rb rc t.symm)) (fun t => l (j rc rd t))
  exact five (A := one G r) (B := A) (C := B) (D := one G c) (F := one G d)
    ⟨disjoint_singleton_left.mpr (fun i => (ha r i).1 rfl),r,rfl,a,ia,ra⟩
    ⟨disjoint_singleton_left.mpr (fun i => (hb r i).1 rfl),r,rfl,b,ib,rb⟩
    (linked_one (distinct_adj s rc) rc)
    (linked_one (distinct_adj s rd) rd)
    ⟨dis,a,ia,b,ib,ab⟩
    ⟨disjoint_singleton_right.mpr (fun i => (ha c i).2.1 rfl),ta⟩
    ⟨disjoint_singleton_right.mpr offA,a,ia,d,rfl,G.adj_symm da⟩
    ⟨disjoint_singleton_right.mpr offB,b,ib,c,rfl,bc⟩
    ⟨disjoint_singleton_right.mpr (fun i => (hb d i).2.1 rfl),tb⟩
    (linked_one (distinct_adj s cd) cd)

theorem belt_four [Fintype V] [Finite E] (s : G.Simple) (t : G.Planar)
    (h : Fary.Belt G r [a,b,c,d]) (p : G.Paintable 4 {r}ᶜ) : G.Colorable 4 := by
  obtain ⟨f,g⟩ := p
  by_contra m
  have u := h.nd
  simp at u
  have small : (G.lastSet r).card ≤ 4 := by
    have w : G.lastSet r = [a,b,c,d].toFinset := by ext;rw [lastSet_mem,List.mem_toFinset,h.mem]
    rw [w,List.toFinset_card_of_nodup h.nd]
    exact le_rfl
  exact t.no_wagner.1 (cross_four s h (g.injective_neighbors s.1 small m).1
    (g.required_chain s.1 small m ((h.mem a).mp (by simp)) ((h.mem c).mp (by simp)) (by grind))
    (g.required_chain s.1 small m ((h.mem b).mp (by simp)) ((h.mem d).mp (by simp)) (by grind)))

end Xu.UGraph
