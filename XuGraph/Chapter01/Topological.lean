import XuGraph.Chapter01.MinimumCycles
import XuGraph.Chapter01.Counting
import Mathlib.Data.Fin.Tuple.Sort

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {x y : V}

theorem acyclic_iff :
    Chain.Acyclic D.step ↔ ∀ x y, D.Arc x y → ¬ D.Reaches y x := by
  constructor
  · rintro h x y ⟨e,a⟩ r
    obtain ⟨p⟩ := Chain.of_reach (R := D.step) r
    obtain ⟨q,nd,_,_⟩ := p.erase_repetitions
    let w : D.DirectedWalk x x := .cons e a q
    exact h ⟨w.length,x,w,D.directed_cycle w (Nat.succ_pos _) nd,rfl⟩
  · rintro h ⟨_,x,p,hp,rfl⟩
    have pos := hp.1
    cases p with
    | nil => exact Nat.lt_irrefl 0 pos
    | cons e a q => exact h _ _ ⟨e,a⟩ q.reach

theorem reachable_monotone {α : Type*} [Preorder α] {f : V → α}
    (rise : ∀ u v, D.Arc u v → f u < f v) (h : D.Reaches x y) : f x ≤ f y := by
  induction h with
  | refl => exact le_rfl
  | tail _ a ih => exact ih.trans (rise _ _ a).le

theorem acyclic_of_order {α : Type*} [Preorder α] (f : V → α)
    (rise : ∀ u v, D.Arc u v → f u < f v) : Chain.Acyclic D.step :=
  D.acyclic_iff.mpr (fun u v a r => (rise u v a).not_ge (D.reachable_monotone rise r))

theorem acyclic_asymm (h : Chain.Acyclic D.step) (a : D.Arc x y) : ¬ D.Arc y x :=
  fun b => D.acyclic_iff.mp h x y a (.single b)

theorem acyclic_simple_underlying (s : D.Simple) (h : Chain.Acyclic D.step) : D.underlying.Simple := by
  refine ⟨s.1,fun a b eq => ?_⟩
  rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
  · exact s.2 (Prod.ext l r)
  exact (D.acyclic_asymm h (show D.Arc (D.tail a) (D.head a) from ⟨a,rfl⟩)
    ⟨b,Prod.ext r.symm l.symm⟩).elim

variable [Fintype V]

noncomputable def ancestors (x : V) : Finset V := by
  classical
  exact univ.filter fun u => D.Reaches u x

theorem ancestor_lt (r : D.Reaches x y) (n : ¬D.Reaches y x) :
    #(D.ancestors x) < #(D.ancestors y) := by
  classical
  apply card_lt_card
  refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans r⟩,?_⟩
  intro sub
  exact n (mem_filter.mp (sub (show y ∈ D.ancestors y from mem_filter.mpr ⟨mem_univ _,.refl⟩))).2

def Topological (label : V ≃ Fin D.order) := ∀ u v, D.Arc u v → label u < label v

theorem topological_order (h : Chain.Acyclic D.step) :
    ∃ label : V ≃ Fin D.order, D.Topological label := by
  let e := (Fintype.equivFin V).symm
  let r := fun j => #(D.ancestors (e j))
  let f := (Tuple.sort r).trans e
  refine ⟨f.symm,fun u v a => ?_⟩
  have lt := D.ancestor_lt (Relation.ReflTransGen.single a) (D.acyclic_iff.mp h u v a)
  apply lt_of_not_ge
  intro le
  have greater : #(D.ancestors (f (f.symm v))) ≤ #(D.ancestors (f (f.symm u))) :=
    Tuple.monotone_sort r le
  rw [f.apply_symm_apply,f.apply_symm_apply] at greater
  exact lt.not_ge greater

theorem acyclic_iff_topological :
    Chain.Acyclic D.step ↔ ∃ label : V ≃ Fin D.order, D.Topological label :=
  ⟨D.topological_order,fun ⟨f,h⟩ => D.acyclic_of_order f h⟩

variable [Fintype E] [DecidableEq V]

theorem source (h : Chain.Acyclic D.step) : ∃ x, D.inDegree x = 0 := by
  obtain ⟨f,hf⟩ := D.topological_order h
  have pos := Fintype.card_pos_iff.mpr D.vertices
  let z : Fin D.order := ⟨0,pos⟩
  let x := f.symm z
  refine ⟨x,sum_eq_zero ?_⟩
  intro e _
  apply if_neg
  intro eq
  have lt := hf (D.tail e) x ⟨e,Prod.ext rfl eq⟩
  rw [show f x = z from f.apply_symm_apply _] at lt
  exact Nat.not_lt_zero _ lt

theorem minIn_eq_zero (h : Chain.Acyclic D.step) : D.minIn = 0 := by
  obtain ⟨x,eq⟩ := D.source h
  exact Nat.eq_zero_of_le_zero ((show D.minIn ≤ D.inDegree x from inf'_le _ (mem_univ _)).trans eq.le)

theorem minOut_eq_zero (h : Chain.Acyclic D.step) : D.minOut = 0 :=
  D.reverse.minIn_eq_zero (D.reverse_acyclic.mpr h)

theorem cycle_of_size (s : D.Simple) (many : D.order * (D.order - 1) < 2 * D.size) :
    ∃ n, Chain.CycleLength D.step n := by
  by_contra no
  have up : D.size ≤ D.order * (D.order - 1) / 2 :=
    D.underlying.size_bound (D.acyclic_simple_underlying s no)
  omega

end Xu.DGraph
