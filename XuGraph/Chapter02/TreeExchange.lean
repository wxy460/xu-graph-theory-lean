import XuGraph.Chapter02.FundamentalBonds

namespace Xu.UGraph
open Finset

variable {V E : Type*} (G : UGraph V E) {F H : Finset E} {a b : E}

abbrev TreeNode := {F : Finset E // G.SpanningTree F}

variable [Fintype V]

theorem spanning_tree_size (t : G.SpanningTree F) : F.card + 1 = G.order := by
  have h := ((G.onEdges F).tree_size.mp t).2
  rwa [size,Fintype.card_coe] at h

theorem tree_of_forest_size (h : (G.onEdges F).Forest) (eq : F.card + 1 = G.order) :
    G.SpanningTree F := by
  have f := (G.onEdges F).forest_size.mp h
  rw [size,Fintype.card_coe] at f
  exact ⟨(G.onEdges F).connected_iff_one.mpr (Nat.add_left_cancel (f.trans eq.symm)),h⟩

variable [DecidableEq E]

def treeGraph : SimpleGraph G.TreeNode where
  Adj A B := A ≠ B ∧ (A.val ∩ B.val).card + 2 = G.order
  symm := fun _ _ h => ⟨Ne.symm h.1,by rw [inter_comm];exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Exchange (A B : G.TreeNode) :=
  ∃ a ∈ A.val, ∃ b ∉ A.val, B.val = insert b (A.val.erase a)

theorem exchange_adj {A B : G.TreeNode} (step : G.Exchange A B) : G.treeGraph.Adj A B := by
  obtain ⟨a,m,b,n,eq⟩ := step
  have sub : A.val ∩ B.val = A.val.erase a := by
    rw [eq]
    ext i
    rw [mem_inter,mem_insert,mem_erase]
    by_cases e : i = b
    · simp [e,n]
    tauto
  refine ⟨?_,?_⟩
  · intro r
    have u : b ∈ B.val := by rw [eq];exact mem_insert_self _ _
    exact n (r.symm ▸ u)
  rw [sub,show (2 : ℕ) = 1+1 from rfl,← Nat.add_assoc,card_erase_add_one m]
  exact G.spanning_tree_size A.property

theorem spanning_exchange (f : G.SpanningTree F) (h : G.SpanningTree H) (m : a ∈ F)
    (out : a ∉ H) : ∃ b ∈ H, b ∉ F ∧ G.SpanningTree (insert b (F.erase a)) := by
  obtain ⟨S,c⟩ := G.forest_on_iff.mp f.2 _ m
  obtain ⟨u,x,y,z,r⟩ : a ∈ G.cut S := (c a m).mpr rfl
  obtain ⟨b,t⟩ := (G.onEdges H).connected_iff_cut.mp h.1 S ⟨u,x⟩ ⟨y,z⟩
  have n : b.val ∉ F := fun mb => out (((c b mb).mp t) ▸ b.property)
  refine ⟨b,b.property,n,G.tree_of_forest_size (G.forest_insert
    (G.forest_mono f.2 (erase_subset a F)) (S := S) ?_ (show b.val ∈ G.cut S from t)) ?_⟩
  · intro i l v
    exact (mem_erase.mp l).1 ((c i (mem_of_mem_erase l)).mp v)
  rw [card_insert_of_notMem (fun l => n (mem_of_mem_erase l)),card_erase_add_one m]
  exact G.spanning_tree_size f

theorem exchange_sequence (A B : G.TreeNode) :
    Relation.ReflTransGen G.Exchange A B := by
  suffices ∀ k : ℕ, ∀ T : G.TreeNode, (T.val \ B.val).card = k →
      Relation.ReflTransGen G.Exchange T B from this _ A rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T eq
    by_cases same : T.val ⊆ B.val
    · have e := eq_of_subset_of_card_le same (Nat.le_of_add_le_add_right
        ((G.spanning_tree_size B.property).trans (G.spanning_tree_size T.property).symm).le)
      rw [show T = B from Subtype.ext e]
    obtain ⟨a,m,n⟩ := not_subset.mp same
    obtain ⟨b,hb,o,s⟩ := G.spanning_exchange T.property B.property m n
    let U : G.TreeNode := ⟨_,s⟩
    have lt : (U.val \ B.val).card < k := by
      rw [← eq]
      apply card_lt_card
      constructor
      · intro i w
        obtain ⟨u,v⟩ := mem_sdiff.mp w
        have l := (mem_insert.mp u).resolve_left fun t => v (t.symm ▸ hb)
        exact mem_sdiff.mpr ⟨mem_of_mem_erase l,v⟩
      intro sub
      have u := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨m,n⟩))).1
      exact notMem_erase _ _ ((mem_insert.mp u).resolve_left (fun r => o (r ▸ m)))
    exact .head (show G.Exchange T U from ⟨a,m,b,o,rfl⟩) (ih _ lt U rfl)

theorem tree_graph_connected [Fintype E] (c : G.Connected) : G.treeGraph.Connected := by
  obtain ⟨F,h⟩ := G.spanning_tree_iff.mpr c
  haveI : Nonempty G.TreeNode := ⟨⟨F,h⟩⟩
  constructor
  intro A B
  apply (SimpleGraph.reachable_iff_reflTransGen _ _).mpr
  exact Relation.ReflTransGen.mono (fun _ _ => G.exchange_adj) (G.exchange_sequence A B)

end Xu.UGraph
