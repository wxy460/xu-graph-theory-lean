import XuGraph.Chapter01.BondyChvatal

namespace Xu.Hamilton
open Finset SimpleGraph UGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}

theorem size_compl (G : SimpleGraph V) :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  have dis : Disjoint G.edgeFinset Gᶜ.edgeFinset := disjoint_edgeFinset.mpr disjoint_compl_right
  have eq : (G ⊔ Gᶜ).edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
    edgeFinset_inj.mpr sup_compl_eq_top
  rw [← card_union_of_disjoint dis,← edgeFinset_sup,eq,
    card_edgeFinset_top_eq_card_choose_two]

theorem degree_pair (G : SimpleGraph V) (ne : x ≠ y) :
    G.degree x + G.degree y ≤ #G.edgeFinset + 1 := by
  have sub := card_le_card (union_subset (G.incidenceFinset_subset x) (G.incidenceFinset_subset y))
  have one : #(G.incidenceFinset x ∩ G.incidenceFinset y) ≤ 1 := by
    rw [card_le_one_iff]
    intro a b ha hb
    simp only [mem_inter,incidenceFinset_eq_filter,mem_filter] at ha hb
    exact Sym2.eq_of_ne_mem ne ha.1.2 ha.2.2 hb.1.2 hb.2.2
  rw [← card_incidenceFinset_eq_degree,← card_incidenceFinset_eq_degree,
    ← card_union_add_card_inter]
  exact Nat.add_le_add sub one

theorem choose_step (n : ℕ) (pos : 0 < n) : n.choose 2 = (n-1).choose 2 + (n-1) := by
  cases n with
  | zero => omega
  | succ k => rw [Nat.choose_succ_succ,Nat.choose_one_right,Nat.add_sub_cancel,add_comm]

theorem edge_ore (n : 3 ≤ Fintype.card V)
    (many : (Fintype.card V - 1).choose 2 + 1 < #G.edgeFinset) : OreCondition G := by
  intro a b ne _
  have total := size_compl G
  rw [choose_step _ (by omega)] at total
  have pair := degree_pair Gᶜ ne
  rw [degree_compl,degree_compl] at pair
  simp only [edgeFinset_card,← Nat.card_eq_fintype_card] at total pair many ⊢
  omega

variable [Nonempty V]

theorem edge_threshold (n : 3 ≤ Fintype.card V)
    (many : (Fintype.card V - 1) * (Fintype.card V - 2) / 2 + 1 < #G.edgeFinset) :
    HasCycle G := by
  apply ore n
  apply edge_ore n
  rwa [Nat.choose_two_right,Nat.sub_sub]

omit [Fintype V] [Nonempty V] in
def pendantClique (x y : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ (a = x → b = y) ∧ (b = x → a = y)
  symm _ _ h := ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Nonempty V] in
theorem pendant_degree (ne : x ≠ y) : (pendantClique x y).degree x = 1 := by
  have eq : (pendantClique x y).neighborFinset x = {y} := by
    ext v
    rw [mem_neighborFinset,mem_singleton]
    exact ⟨fun h => h.2.1 rfl,fun h => h.symm ▸
      (show (pendantClique x y).Adj x y from ⟨ne,fun _ => rfl,fun e => (ne e.symm).elim⟩)⟩
  rw [← card_neighborFinset_eq_degree,eq,card_singleton]

omit [Nonempty V] in
theorem pendant_size (ne : x ≠ y) : #(pendantClique x y).edgeFinset =
    (Fintype.card V - 1) * (Fintype.card V - 2) / 2 + 1 := by
  let H := (pendantClique x y)ᶜ
  have eq : H.edgeFinset = H.incidenceFinset x := by
    refine Subset.antisymm ?_ (H.incidenceFinset_subset _)
    intro e
    rw [incidenceFinset_eq_filter,mem_filter]
    intro m
    refine ⟨m,?_⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨n,f⟩ := (compl_adj ..).mp (mem_edgeFinset.mp m)
      rw [Sym2.mem_iff]
      by_contra! h
      exact f ⟨n,fun e => (h.1 e.symm).elim,fun e => (h.2 e.symm).elim⟩
  have pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  have total := size_compl (pendantClique x y)
  have le := (pendantClique x y).degree_lt_card_verts x
  rw [pendant_degree ne] at le
  rw [eq,card_incidenceFinset_eq_degree,degree_compl,pendant_degree ne,
    choose_step _ pos,Nat.choose_two_right,show Fintype.card V - 1 - 1 = Fintype.card V - 2 by omega] at total
  omega

theorem pendant_nonhamiltonian (n : 3 ≤ Fintype.card V) (ne : x ≠ y) :
    ¬HasCycle (pendantClique x y) := by
  let P := asGraph (pendantClique x y)
  obtain ⟨z,hz⟩ : ∃ z, z ∉ ({x,y} : Finset V) := by
    by_contra! h
    have eq := eq_univ_of_forall h
    have c := congrArg card eq
    rw [card_pair ne,card_univ] at c
    omega
  simp only [mem_insert,mem_singleton,not_or] at hz
  intro h
  have no := P.hamilton_no_cut h y
  have r := (P.connected_after_iff (P.hamilton_connected h) y ⟨x,ne⟩).mp no
    ⟨x,ne⟩ ⟨z,hz.2⟩
  suffices t : ∀ v, (P.withoutVertex y).r ⟨x,ne⟩ v → v.val = x from hz.1 (t _ r)
  intro v reach
  induction reach with
  | refl => rfl
  | @tail u v _ a ih =>
    have e := (asGraph_adj (pendantClique x y) _ _).mp a
    exact (v.property (e.2.1 ih)).elim

end Xu.Hamilton
