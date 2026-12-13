import XuGraph.Chapter05.Domino

namespace Xu.Domino
open Finset
variable {A : Finset Cell}

abbrev Step (A : Finset Cell) :=
  {e : A × A // adjacent e.1.val e.2.val ∧ parity e.1.val = 1}

def graph (A : Finset Cell) [Nonempty A] : UGraph A (Step A) :=
  ⟨inferInstance,fun e => s(e.val.1,e.val.2)⟩

def part (A : Finset Cell) (i : ℕ) : Set A := {p | parity p.val = i}

theorem part_size (i : ℕ) :
    (part A i).ncard = (A.filter (fun p => parity p = i)).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun p _ => p.val) (fun p h => mem_filter.mpr ⟨p.property,h⟩)
    (fun _ _ _ _ a => Subtype.ext a) ?_
  intro p h
  obtain ⟨a,b⟩ := mem_filter.mp h
  exact ⟨⟨p,a⟩,b,rfl⟩

variable [Nonempty A]

def partition (x : (part A 1).Nonempty) (y : (part A 0).Nonempty) : (graph A).Sides where
  X := part A 1
  Y := part A 0
  xne := x
  yne := y
  apart := Set.disjoint_left.mpr fun _ h t => one_ne_zero ((Eq.symm h).trans t)
  total p := by
    simp only [part,Set.mem_setOf_eq,parity]
    omega
  cross e := by
    have a := opposite e.property.1
    rw [e.property.2] at a
    exact ⟨e.val.1,e.property.2,e.val.2,show parity _ = 0 by omega,rfl⟩

omit [Nonempty A] in
theorem step_right (e : Step A) : parity e.val.2.val = 0 := by
  have a := opposite e.property.1
  rw [e.property.2] at a
  omega

theorem simple : (graph A).Simple := by
  constructor
  · intro e
    simp only [graph,UGraph.Loop,Sym2.mk_isDiag_iff]
    intro a
    exact one_ne_zero (e.property.2.symm.trans ((congrArg (fun x : A => parity x.val) a).trans
      (step_right e)))
  intro e f h
  rcases Sym2.eq_iff.mp h with a|a
  · exact Subtype.ext (Prod.ext a.1 a.2)
  exact (one_ne_zero (e.property.2.symm.trans ((congrArg (fun x : A => parity x.val) a.1).trans
    (step_right f)))).elim

local instance : Nonempty (board 4 false) := ⟨⟨(0,1),by decide⟩⟩

theorem figure58_graph : (graph (board 4 false)).Simple ∧
    (part (board 4 false) 1).ncard = 8 ∧ (part (board 4 false) 0).ncard = 6 ∧
    ¬ ∃ M, (graph (board 4 false)).PerfectMatching M := by
  have a := (part_size 1).trans colors_four.2
  have b := (part_size 0).trans colors_four.1
  refine ⟨simple,a,b,?_⟩
  rintro ⟨M,h⟩
  let B := partition (A := board 4 false) (Set.nonempty_of_ncard_ne_zero (by rw [a];decide))
    (Set.nonempty_of_ncard_ne_zero (by rw [b];decide))
  exact (show (8 : ℕ) ≠ 6 by decide) (a.symm.trans ((((B.perfect h.1).mp h).2).trans b))

end Xu.Domino
