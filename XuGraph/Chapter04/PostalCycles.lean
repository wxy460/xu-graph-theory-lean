import XuGraph.Chapter04.OddPost
import XuGraph.Chapter02.VectorSupport

namespace Xu.UGraph
open Finset
variable {V E : Type*} (G : UGraph V E) [DecidableEq V] [DecidableEq E] [Fintype V]
    {S : Finset E} {L : List E}

def evenLists (L : List E) := L.sublists.filter fun B =>
  decide (B.toFinset ≠ ∅ ∧ ∀ v, G.degreeOn B.toFinset v % 2 = 0)

def cycleLists (L : List E) :=
  let A := G.evenLists L
  A.filter fun B => A.all fun C => decide (C.toFinset ⊆ B.toFinset → B.toFinset ⊆ C.toFinset)

theorem even_lists {B : List E} :
    B ∈ G.evenLists L ↔ B.Sublist L ∧ B.toFinset.Nonempty ∧ G.EvenOn B.toFinset := by
  simp only [evenLists,List.mem_filter,List.mem_sublists,decide_eq_true_eq,nonempty_iff_ne_empty,
    EvenOn,Nat.even_iff]

theorem covers_even_lists (l : ∀ e, e ∈ L) (m : S.Nonempty) (h : G.EvenOn S) :
    ∃ B ∈ G.evenLists L, List.toFinset B = S := by
  let B := L.filter fun i => decide (i ∈ S)
  have eq : B.toFinset = S := by ext; simp [B,l]
  exact ⟨B,G.even_lists.mpr ⟨List.filter_sublist,eq.symm ▸ m,eq.symm ▸ h⟩,eq⟩

theorem cycle_lists (l : ∀ e, e ∈ L) {B : List E} :
    B ∈ G.cycleLists L ↔ B.Sublist L ∧ Chain.CycleEdges G.step B.toFinset := by
  simp only [cycleLists,List.mem_filter,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨m,k⟩
    obtain ⟨s,⟨e,t⟩,v⟩ := G.even_lists.mp m
    obtain ⟨C,u,i,a⟩ := G.cycle_in_even v t
    obtain ⟨b,w,eq⟩ := G.covers_even_lists l ⟨e,i⟩ (G.cycle_degree a).1
    have sub := k b w
    rw [eq] at sub
    exact ⟨s,(Subset.antisymm u (sub u)) ▸ a⟩
  rintro ⟨s,a⟩
  refine ⟨G.even_lists.mpr ⟨s,a.nonempty,(G.cycle_degree a).1⟩,fun C c d => ?_⟩
  obtain ⟨_,⟨i,m⟩,k⟩ := G.even_lists.mp c
  exact ((G.cycle_minimal a (d m)).2.2 _ d k m).ge

theorem lists_all_cycles (l : ∀ e, e ∈ L) (S : Finset E) :
    Chain.CycleEdges G.step S ↔ ∃ B ∈ G.cycleLists L, B.toFinset = S := by
  constructor
  · intro c
    obtain ⟨B,m,e⟩ := G.covers_even_lists l c.nonempty (G.cycle_degree c).1
    exact ⟨B,(G.cycle_lists l).mpr ⟨(G.even_lists.mp m).1,e.symm ▸ c⟩,e⟩
  rintro ⟨B,k,rfl⟩
  exact ((G.cycle_lists l).mp k).2

end Xu.UGraph
