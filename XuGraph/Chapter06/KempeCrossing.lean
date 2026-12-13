import XuGraph.Chapter06.Kempe
import XuGraph.Chapter03.FaryBelt
import XuGraph.Chapter03.OuterPairs

namespace Xu.UGraph
open Set Cluster
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {r a b c d e : V}

theorem cross_five [Finite V] (s : G.Simple) (h : Fary.Belt G r [a,b,c,d,e])
    {f : V → Fin 5} (j : InjOn f {z | G.Adj r z})
    (m : c ∈ G.island (twoColors r f (f a) (f c)) a)
    (n : d ∈ G.island (twoColors r f (f b) (f d)) b) :
    (Grid.graph Grid.k5E).MinorOf G := by
  have ra := (h.mem a).mp (by simp)
  have rb := (h.mem b).mp (by simp)
  have rc := (h.mem c).mp (by simp)
  have rd := (h.mem d).mp (by simp)
  have re := (h.mem e).mp (by simp)
  have ea : G.Adj e a := h.endEdge _ _ rfl rfl
  have chain := h.chain
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true] at chain
  obtain ⟨ab,bc,cd,de⟩ := chain
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  obtain ⟨⟨u,v,w,k⟩,⟨p,q,t⟩,⟨l,g⟩,_⟩ := nd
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
  have offA {x} (i : G.Adj r x) (ax : a ≠ x) (cx : c ≠ x) : x ∉ A.carrier := by
    intro z
    exact (ha x z).2.2.elim (fun t => ax (j ra i t.symm)) (fun t => cx (j rc i t.symm))
  have offB {x} (i : G.Adj r x) (bx : b ≠ x) (dx : d ≠ x) : x ∉ B.carrier := by
    intro z
    exact (hb x z).2.2.elim (fun t => bx (j rb i t.symm)) (fun t => dx (j rd i t.symm))
  have avoid {T : Set V} (x : d ∉ T) (y : e ∉ T) : Disjoint T (edge de).carrier := by
    apply disjoint_left.mpr
    rintro z i (rfl|rfl)
    · exact x i
    exact y i
  refine five (A := one G r) (B := A) (C := B) (D := one G c) (F := edge de)
    ⟨disjoint_singleton_left.mpr (fun i => (ha r i).1 rfl),r,rfl,a,ia,ra⟩
    ⟨disjoint_singleton_left.mpr (fun i => (hb r i).1 rfl),r,rfl,b,ib,rb⟩
    (linked_one (distinct_adj s rc) rc)
    ⟨avoid (distinct_adj s rd).symm (distinct_adj s re).symm,r,rfl,d,.inl rfl,rd⟩
    ⟨dis,a,ia,b,ib,ab⟩
    ⟨disjoint_singleton_right.mpr (fun i => (ha c i).2.1 rfl),ta⟩
    ⟨avoid (offA rd w l) (offA re k g),a,ia,e,.inr rfl,G.adj_symm ea⟩
    ⟨disjoint_singleton_right.mpr (offB rc p (Ne.symm l)),b,ib,c,rfl,bc⟩
    ⟨avoid (fun i => (hb d i).2.1 rfl) (offB re t (distinct_adj s de)),?_⟩
    ⟨avoid (Ne.symm l) (Ne.symm g),c,rfl,d,.inl rfl,cd⟩
  exact tb.mono Subset.rfl (singleton_subset_iff.mpr (.inl rfl))

theorem belt_five [Fintype V] [Finite E] (s : G.Simple) (t : G.Planar)
    (h : Fary.Belt G r [a,b,c,d,e]) (p : G.Paintable 5 {r}ᶜ)
    (small : (G.lastSet r).card ≤ 5) : G.Colorable 5 := by
  obtain ⟨f,g⟩ := p
  by_contra m
  have u := h.nd
  simp at u
  exact t.no_wagner.1 (cross_five s h (g.injective_neighbors s.1 small m).1
    (g.required_chain s.1 small m ((h.mem a).mp (by simp)) ((h.mem c).mp (by simp)) (by grind))
    (g.required_chain s.1 small m ((h.mem b).mp (by simp)) ((h.mem d).mp (by simp)) (by grind)))

end Xu.UGraph
