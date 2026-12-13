import XuGraph.Chapter05.CriticalEdges
import XuGraph.Chapter04.ConnectivityExamples

namespace Xu.UGraph
open Set BondyCut
variable {V E : Type*} {G : UGraph V E} {x : V} {A B : Finset V} {P Q : Set V}

theorem IndepOn.gap_union (g : Chain.Gap G.step A B) (p : P ⊆ A) (q : Q ⊆ B)
    (i : G.IndepOn P) (j : G.IndepOn Q) : G.IndepOn (P ∪ Q) := by
  rintro a (u|u) b (v|v) h
  · exact i _ u _ v h
  · exact g.missing _ (p u) _ (q v) h
  · exact g.missing _ (p v) _ (q u) (G.adj_symm h)
  exact j _ u _ v h

theorem CriticalSplit.side_edge (g : Chain.Gap G.step A B) (c : G.Connected)
    (d : rest A B = {x}) : ∃ a ∈ A, ∃ e, G.ends e = s(x,a) := by
  obtain ⟨b,i⟩ := g.right
  obtain ⟨e,a,h,y,j,v⟩ := G.connected_iff_cut.mp c A g.left ⟨b,fun k => Finset.disjoint_left.mp g.disjoint k i⟩
  have m : y ∈ rest A B := fun w => w.elim j (fun k => g.missing _ h _ k ⟨e,v⟩)
  rw [d,mem_singleton_iff] at m
  subst y
  exact ⟨a,h,e,v.trans Sym2.eq_swap⟩

theorem CriticalSplit.misses (d : rest A B = {x}) : x ∉ A ∧ x ∉ B := by
  have m : x ∈ rest A B := by rw [d];exact rfl
  exact ⟨fun i => m (.inl i),fun i => m (.inr i)⟩

theorem AlphaCritical.split [Finite V] (h : G.AlphaCritical) (g : Chain.Gap G.step A B)
    (c : G.Connected) (d : rest A B = {x}) :
    ∃ P ⊆ (A : Set V), ∃ Q ⊆ (B : Set V), G.IndepOn P ∧ G.IndepOn (insert x Q) ∧
      P.ncard + Q.ncard = G.independenceNumber := by
  obtain ⟨a,m,e,r⟩ := CriticalSplit.side_edge g c d
  obtain ⟨S,v,i,_,k⟩ := h.witness r
  have u := CriticalSplit.misses d
  have w : a ≠ x := fun r => u.1 (r ▸ m)
  let P := S ∩ (A : Set V)
  let Q := S ∩ (B : Set V)
  have p : P ⊆ A := inter_subset_right
  have q : Q ⊆ B := inter_subset_right
  refine ⟨P,p,Q,q,(v.1.onSet.mono inter_subset_left).recover_at r
    (.inl fun t => u.1 (p t)),?_,?_⟩
  · have j : insert x Q ⊆ S := insert_subset i inter_subset_left
    refine (v.1.onSet.mono j).recover_at r (.inr ?_)
    rintro (z|z)
    · exact w z
    exact Finset.disjoint_left.mp g.disjoint m (q z)
  have eq : P ∪ Q = S \ {x} := by
    rw [← d,rest,diff_eq,compl_compl,inter_union_distrib_left]
  have sep : Disjoint P Q := (Finset.disjoint_coe.mpr g.disjoint).mono p q
  rw [← ncard_union_eq sep,eq,ncard_diff_singleton_of_mem i,k,Nat.add_sub_cancel]

theorem AlphaCritical.no_one [Finite V] (h : G.AlphaCritical) (g : Chain.Gap G.step A B)
    (c : G.Connected) (d : rest A B = {x}) : False := by
  obtain ⟨P,p,Q,q,i,j,e⟩ := h.split g c d
  have r : rest B A = {x} := by rw [rest,union_comm];exact d
  obtain ⟨U,u,W,w,k,l,t⟩ := h.split (turn g) c r
  have a := (IndepOn.gap_union g p u i k).bound h.1
  have b := (IndepOn.gap_union g w q (l.mono (subset_insert _ _))
    (j.mono (subset_insert _ _))).insert h.1 (x := x) (fun v m =>
      m.elim (fun y => l x (mem_insert _ _) v (mem_insert_of_mem _ y))
        fun y => j x (mem_insert _ _) v (mem_insert_of_mem _ y))
  have f := b.bound
  have d1 : Disjoint P U := (Finset.disjoint_coe.mpr g.disjoint).mono p u
  have d2 : Disjoint W Q := (Finset.disjoint_coe.mpr g.disjoint).mono w q
  have m := CriticalSplit.misses d
  have z : x ∉ W ∪ Q := fun v => v.elim (fun y => m.1 (w y)) fun y => m.2 (q y)
  rw [ncard_insert_of_notMem z,ncard_union_eq d2] at f
  rw [ncard_union_eq d1] at a
  omega

theorem AlphaCritical.two [Fintype V] (h : G.AlphaCritical) (c : G.Connected)
    (n : 3 ≤ G.order) : G.KConnected 2 := by
  by_cases t : ∀ x y, x ≠ y → G.Adj x y
  · rw [KConnected,vertexConnectivity,Chain.connectivity_complete (R := G.step) t]
    unfold order at n
    omega
  push Not at t
  obtain ⟨S,m,r⟩ := Chain.connectivity_noncomplete (R := G.step) t
  obtain ⟨A,B,g,e⟩ := m.gap
  unfold order at n
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have j : 1 ≤ Chain.connectivity G.step := G.one_connected.mpr c
  have f := rest_size g.disjoint
  rw [Nat.card_eq_fintype_card] at f
  change 2 ≤ Chain.connectivity G.step
  by_contra! u
  obtain ⟨x,w⟩ := ncard_eq_one.mp (show (rest A B).ncard = 1 by omega)
  exact h.no_one g c w

theorem BetaCritical.two [Fintype V] (h : G.BetaCritical) (c : G.Connected)
    (n : 3 ≤ G.order) : G.KConnected 2 :=
  (beta_iff_alpha.mp h).two c n

end Xu.UGraph
