import XuGraph.Chapter05.Independent
import XuGraph.Chapter02.TreeExchange
import XuGraph.Chapter02.TreeDegrees

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {p : V → Bool} {T : Finset E} {S : Set V}

def insideEdgeSet (G : UGraph V E) (S : Set V) :=
  {e | G.endpoint e false ∈ S ∧ G.endpoint e true ∈ S}

theorem avoid_internal (G : UGraph V E) (S : Set V) :
    G.IndepOn (S \ ((fun e => G.endpoint e false) '' G.insideEdgeSet S)) := by
  rintro x ⟨i,u⟩ y ⟨j,v⟩ ⟨e,g⟩
  have t := Sym2.eq_iff.mp ((G.pair e).symm.trans g)
  rcases t with ⟨a,b⟩|⟨a,b⟩
  · exact u ⟨e,⟨a.symm ▸ i,b.symm ▸ j⟩,a⟩
  exact v ⟨e,⟨a.symm ▸ j,b.symm ▸ i⟩,a⟩

theorem independence_internal [Finite V] [Finite E] (l : G.Loopless) (S : Set V) :
    S.ncard ≤ G.independenceNumber + (G.insideEdgeSet S).ncard := by
  have k := (G.avoid_internal S).bound l
  let B := (fun e => G.endpoint e false) '' G.insideEdgeSet S
  have t : B ⊆ S := by rintro _ ⟨e,i,rfl⟩;exact i.1
  have w : B.ncard ≤ (G.insideEdgeSet S).ncard := ncard_image_le
  change (S \ B).ncard ≤ _ at k
  rw [ncard_diff t] at k
  omega

theorem internal_off_tree (b : (G.onEdges T).Bipartition p) (a : Bool) :
    G.insideEdgeSet {x | p x = a} ⊆ (T : Set E)ᶜ := by
  intro e i j
  exact b.2 _ _ ⟨⟨e,j⟩,G.pair e⟩ ((show p _ = a from i.1).trans (Eq.symm i.2))

theorem tree_independent_estimate [Fintype V] [Fintype E] (l : G.Loopless)
    (b : (G.onEdges T).Bipartition p) :
    G.order + T.card ≤ 2*G.independenceNumber + G.size := by
  let A := {x | p x = false}
  let B := {x | p x = true}
  have d : Disjoint A B := disjoint_left.mpr (by simp [A,B])
  have e : Disjoint (G.insideEdgeSet A) (G.insideEdgeSet B) :=
    disjoint_left.mpr fun _ i j => disjoint_left.mp d i.1 j.1
  have r := ncard_le_ncard (union_subset (internal_off_tree b false) (internal_off_tree b true))
  change (G.insideEdgeSet A ∪ G.insideEdgeSet B).ncard ≤ _ at r
  rw [ncard_union_eq e,ncard_compl,ncard_coe_finset,Nat.card_eq_fintype_card] at r
  have q := ncard_union_eq d
  rw [show A ∪ B = univ by ext x;simp [A,B],ncard_univ,Nat.card_eq_fintype_card] at q
  have w := independence_internal l A
  have z := independence_internal l B
  have t := Finset.card_le_univ T
  unfold order size
  omega

theorem connected_cover_bound [Fintype V] [Fintype E] (l : G.Loopless) (c : G.Connected) :
    2 * G.coverNumber ≤ G.size + 1 := by
  have u := gallai_vertices l
  rw [Nat.card_eq_fintype_card] at u
  cases subsingleton_or_nontrivial V with
  | inl h =>
    have t := independence_pos l
    have b := Fintype.card_le_one_iff_subsingleton.mpr h
    omega
  | inr h =>
    obtain ⟨T,m⟩ := G.spanning_tree_iff.mpr c
    obtain ⟨p,b⟩ := (G.onEdges T).tree_bipartite m
    have t := tree_independent_estimate l b
    have k := G.spanning_tree_size m
    unfold order at k t
    omega

end
end Xu.UGraph
