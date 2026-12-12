import XuGraph.Chapter01.Hamilton
import XuGraph.Chapter01.Blocks

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} (G : UGraph V E) {x y : V}

def outsideSet (S : Set V) : Setoid {v // v ∉ S} where
  r := Relation.ReflTransGen (fun a b => G.Adj a.val b.val)
  iseqv := ⟨fun _ => .refl,fun r => Relation.ReflTransGen.symmetric
    (r := fun a b : {v // v ∉ S} => G.Adj a.val b.val)
    (fun _ _ h => G.adj_symm h) r,fun a b => a.trans b⟩

noncomputable def componentsWithout (S : Set V) := Nat.card (Quotient (G.outsideSet S))

noncomputable def partAt (S : Set V) (v : V) : Finset (Quotient (G.outsideSet S)) :=
  if h : v ∉ S then {Quotient.mk (G.outsideSet S) ⟨v,h⟩} else ∅

theorem part_small (S : Set V) (v : V) : #(G.partAt S v) ≤ 1 := by
  unfold partAt
  split <;> simp

theorem part_step (S : Set V) (h : G.Adj x y) (ny : y ∉ S) :
    G.partAt S x ⊆ G.partAt S y := by
  by_cases nx : x ∉ S
  · rw [partAt,partAt,dif_pos nx,dif_pos ny]
    have eq : Quotient.mk (G.outsideSet S) ⟨x,nx⟩ = Quotient.mk (G.outsideSet S) ⟨y,ny⟩ :=
      Quotient.sound (Relation.ReflTransGen.single h)
    rw [eq]
  rw [partAt,dif_neg nx]
  exact empty_subset _

variable [Fintype V]

theorem count_along (S : Set V) (p : G.Walk x y) (nd : p.vertices.tail.Nodup) :
    #(p.vertices.toFinset.biUnion (G.partAt S)) ≤ #(p.vertices.tail.toFinset ∩ S.toFinset) +
      (if y ∈ S then 0 else 1) := by
  induction p with
  | nil a => by_cases m : a ∈ S <;> simp [Chain.vertices,partAt,m]
  | @cons a b c i step q ih =>
    change q.vertices.Nodup at nd
    have cons := q.first_tail
    have d := nd
    rw [cons,List.nodup_cons] at d
    have le := ih d.2
    rw [Chain.vertices,List.tail_cons,List.toFinset_cons,biUnion_insert]
    by_cases hit : b ∈ S
    · have eq : q.vertices.toFinset ∩ S.toFinset =
          insert b (q.vertices.tail.toFinset ∩ S.toFinset) := by
        conv => lhs;rw [cons]
        ext v
        simp only [mem_inter,List.mem_toFinset,List.mem_cons,Set.mem_toFinset,mem_insert]
        grind
      have out : b ∉ q.vertices.tail.toFinset ∩ S.toFinset :=
        fun h => d.1 (List.mem_toFinset.mp (mem_inter.mp h).1)
      rw [eq,card_insert_of_notMem out]
      exact (card_union_le _ _).trans (by have := G.part_small S a;omega)
    have sub : G.partAt S a ⊆ q.vertices.toFinset.biUnion (G.partAt S) :=
      fun _ m => mem_biUnion.mpr ⟨b,List.mem_toFinset.mpr q.start_mem,
        G.part_step S ⟨i,step⟩ hit m⟩
    rw [union_eq_right.mpr sub]
    exact le.trans (Nat.add_le_add_right (card_le_card (inter_subset_inter
      (fun _ z => List.mem_toFinset.mpr (List.mem_of_mem_tail (List.mem_toFinset.mp z))) subset_rfl)) _)

theorem hamilton_delete (h : G.Hamiltonian) {S : Set V} (ne : S.Nonempty) :
    G.componentsWithout S ≤ S.ncard := by
  obtain ⟨a,m⟩ := ne
  obtain ⟨p,cy,all⟩ := h.at_vertex a
  letI := Fintype.ofFinite (Quotient (G.outsideSet S))
  have full : p.vertices.toFinset.biUnion (G.partAt S) = univ := by
    apply eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | _ v =>
      refine mem_biUnion.mpr ⟨v.val,List.mem_toFinset.mpr (all _),?_⟩
      rw [partAt,dif_pos v.property]
      exact mem_singleton_self _
  have bound := G.count_along S p cy.2.1
  rw [full,card_univ,if_pos m,Nat.add_zero] at bound
  rw [componentsWithout,Nat.card_eq_fintype_card,Set.ncard_eq_toFinset_card']
  exact bound.trans (card_le_card inter_subset_right)

theorem hamilton_no_cut (h : G.Hamiltonian) (x : V) : G.ConnectedVertex x := by
  have le := G.hamilton_delete h (Set.singleton_nonempty x)
  rw [Set.ncard_singleton] at le
  rw [ConnectedVertex,CutVertex,G.connected_iff_one.mp (G.hamilton_connected h)]
  exact Nat.not_lt_of_ge le

theorem empty_deletion (h : G.Hamiltonian) :
    ¬G.componentsWithout ∅ ≤ (∅ : Set V).ncard := by
  obtain ⟨v,_,_⟩ := h
  letI : Nonempty (Quotient (G.outsideSet ∅)) :=
    ⟨Quotient.mk (G.outsideSet ∅) ⟨v,by simp⟩⟩
  rw [componentsWithout,Set.ncard_empty,not_le]
  exact Nat.card_pos

end Xu.UGraph
