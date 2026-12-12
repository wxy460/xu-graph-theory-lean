import XuGraph.Chapter03.HamiltonPiece
import XuGraph.Chapter03.GridDrawing

namespace Xu
open Finset
variable {V E : Type*} {G : UGraph V E} [DecidableEq E] {C T : Finset E}

namespace UGraph

theorem cut_walk_parity (S : Set V) (h : ∀ e, e ∈ T ↔ e ∈ G.cut S)
    {x y : V} (p : G.Walk x y) :
    (p.edgeSum (fun e => if e ∈ T then 1 else 0)) % 2 = 0 ↔ (x ∈ S ↔ y ∈ S) := by
  induction p with
  | nil => simp [Chain.edgeSum,Chain.edges]
  | @cons x u y e a p ih =>
    rw [Chain.edgeSum,Chain.edges,List.map_cons,List.sum_cons,← Chain.edgeSum]
    have k := (h e).trans (G.sides (S := S) a)
    by_cases m : e ∈ T
    · rw [if_pos m]
      have d := k.mp m
      by_cases b : (u ∈ S ↔ y ∈ S)
      · have v := ih.mpr b
        have l : ¬(x ∈ S ↔ y ∈ S) := fun t => d (t.trans b.symm)
        rw [Nat.add_mod,v]
        exact iff_of_false (by decide) l
      have v := mt ih.mp b
      have l : x ∈ S ↔ y ∈ S := by tauto
      rw [Nat.add_mod]
      exact iff_of_true (by omega) l
    rw [if_neg m,zero_add,ih]
    have a := not_not.mp (mt k.mpr m)
    rw [a]

theorem cycle_cut_parity (c : Chain.CycleEdges G.step C) (S : Set V)
    (h : ∀ e, e ∈ T ↔ e ∈ G.cut S) : (T ∩ C).card % 2 = 0 := by
  obtain ⟨x,p,k,l⟩ := c
  have a := (cut_walk_parity S h p).mpr Iff.rfl
  rw [← Chain.CycleEdges.sum k.2.2 l,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_comm] at a
  exact a

def useEdge (C : Finset E) (i : E) : ℕ := if i ∈ C then 1 else 0

theorem use_le (C : Finset E) (i : E) : useEdge C i ≤ 1 := by unfold useEdge;split <;> simp

theorem HamiltonEdges.cross [Fintype V] (c : G.HamiltonEdges C) (S : Set V)
    (h : ∀ e, e ∈ T ↔ e ∈ G.cut S) (n : T.Nonempty) :
    0 < ∑ e ∈ T, useEdge C e ∧ (∑ e ∈ T, useEdge C e) % 2 = 0 := by
  obtain ⟨i,hi⟩ := n
  obtain ⟨x,m,y,k,_⟩ := (h i).mp hi
  have a := (G.onEdges C).hamilton_connected c.spans
  obtain ⟨j,r⟩ := (G.onEdges C).connected_iff_cut.mp a S ⟨x,m⟩ ⟨y,k⟩
  simp only [useEdge,sum_boole,Nat.cast_id,filter_mem_eq_inter]
  exact ⟨card_pos.mpr ⟨j.val,mem_inter.mpr ⟨(h _).mpr r,j.property⟩⟩,cycle_cut_parity c.1 S h⟩

end UGraph

namespace Grid
open UGraph
variable [Nonempty V] [Fintype V] {A : E → V × V}

abbrev crosses (A : E → V × V) (S : Finset V) (T : Finset E) :=
  ∀ e, e ∈ T ↔ ¬((A e).1 ∈ S ↔ (A e).2 ∈ S)

theorem cut_hit (c : (graph A).HamiltonEdges C) (S : Finset V) (T : Finset E)
    (h : crosses A S T) (n : T.Nonempty) : 0 < ∑ e ∈ T, useEdge C e :=
  (c.cross (S : Set V) (fun e => (h e).trans ((graph A).sides
    (S := (S : Set V)) (e := e) (x := (A e).1) (y := (A e).2) rfl).symm) n).1

theorem cut_three (c : (graph A).HamiltonEdges C) (S : Finset V) (e f g : E)
    (h : crosses A S {e,f,g}) (d : e ≠ f ∧ e ≠ g ∧ f ≠ g) :
    useEdge C e + useEdge C f + useEdge C g = 2 := by
  have b := c.cross (S : Set V) (fun j => (h j).trans ((graph A).sides
    (S := (S : Set V)) (e := j) (x := (A j).1) (y := (A j).2) rfl).symm)
    (insert_nonempty _ _)
  simp only [sum_insert (by simp [d.1,d.2.1] : e ∉ ({f,g} : Finset E)),
    sum_insert (by simp [d.2.2] : f ∉ ({g} : Finset E)),sum_singleton] at b
  have := use_le C e
  have := use_le C f
  have := use_le C g
  omega

end Grid
end Xu
