import XuGraph.Chapter01.Condensation
import XuGraph.Chapter01.BipartiteCriterion
import XuGraph.Chapter01.IteratedLine

namespace Xu.DGraph
open Finset
variable {V E W F : Type*} {n : ℕ} (D : DGraph V E)

theorem one_regular_cycle [Fintype V] [Fintype E] [DecidableEq V] (h : D.Connected)
    (r : D.Regular 1) : D.DirectedCycle := by
  have bal : D.Balanced := fun x => (r x).1.trans (r x).2.symm
  have size : D.size = D.order := by rw [D.regular_size r,mul_one]
  haveI : Nonempty E := Fintype.card_pos_iff.mp
    (show 0 < D.size from size.symm ▸ (show 0 < D.order from Fintype.card_pos_iff.mpr D.vertices))
  exact D.cycle_of_count ((D.balanced_strong bal).mpr h) size

theorem comparable (t : D.Tournament) (x y : V) (ne : x ≠ y) : D.Arc x y ∨ D.Arc y x :=
  (D.underlying_adj _ _).mp (t.2 _ _ ne)

theorem acyclic_of_transitive (t : D.Transitive) : Chain.Acyclic D.step := by
  apply D.acyclic_iff.mpr
  intro x y a r
  have path (z : V) (q : D.Reaches y z) : D.Arc x z := by
    induction q with
    | refl => exact a
    | tail _ b ih => exact t.2.2 _ _ _ ih b
  exact t.2.1 x x (path x r) (path x r)

theorem tournament_transitive_iff (t : D.Tournament) :
    D.Transitive ↔ Chain.Acyclic D.step :=
  ⟨D.acyclic_of_transitive,D.transitive_of_acyclic (D.tournament_simple t) (D.comparable t)⟩

section upper
variable (n : ℕ) [NeZero n]

def upper : DGraph (Fin n) {p : Fin n × Fin n // p.1 < p.2} :=
  ⟨inferInstance,Subtype.val⟩

theorem upper_arc (x y : Fin n) : (upper n).Arc x y ↔ x < y := by
  refine ⟨?_,fun a => ⟨⟨(x,y),a⟩,rfl⟩⟩
  rintro ⟨⟨⟨i,j⟩,h⟩,eq⟩
  change (i,j) = (x,y) at eq
  cases eq
  exact h

theorem upper_tournament : (upper n).Tournament := by
  refine ⟨⟨fun a => ne_of_lt a.property,?_⟩,?_⟩
  · intro a b eq
    change s(a.val.1,a.val.2) = s(b.val.1,b.val.2) at eq
    rcases Sym2.eq_iff.mp eq with ⟨l,r⟩|⟨l,r⟩
    · exact Subtype.ext (Prod.ext l r)
    · have h := a.property
      rw [l,r] at h
      exact (h.not_ge b.property.le).elim
  · intro x y ne
    rw [underlying_adj,Adj,upper_arc,upper_arc]
    exact ne.lt_or_gt

theorem upper_acyclic : Chain.Acyclic (upper n).step :=
  (upper n).acyclic_of_order id (fun x y => (upper_arc n x y).mp)

theorem upper_transitive : (upper n).Transitive :=
  ((upper n).tournament_transitive_iff (upper_tournament n)).mpr (upper_acyclic n)

theorem sharp_acyclic : (upper n).Simple ∧ Chain.Acyclic (upper n).step ∧
    (upper n).order = n ∧ 2 * (upper n).size = n * (n-1) := by
  have ord : (upper n).order = n := Fintype.card_fin _
  exact ⟨(upper_transitive n).1,upper_acyclic n,ord,by
    rw [(upper n).tournament_size (upper_tournament n),ord]⟩

end upper

theorem transitive_iso_upper [Fintype V] (t : D.Tournament) (h : D.Transitive)
    [NeZero n] (card : D.order = n) : D.Isomorphic (upper n) := by
  obtain ⟨f,hf⟩ := D.topological_order (D.acyclic_of_transitive h)
  let p := f.trans (finCongr card)
  have less (x y : V) (a : D.Arc x y) : p x < p y := hf x y a
  refine (iso_iff h.1.2 (upper_transitive n).1.2).mpr ⟨p,fun x y => ?_⟩
  rw [upper_arc]
  refine ⟨less _ _,fun lt => ?_⟩
  have ne : x ≠ y := fun eq => lt.ne (congrArg p eq)
  exact (D.comparable t x y ne).resolve_right (fun a => lt.not_ge (less y x a).le)

theorem acyclic_iso_upper [Fintype V] (t : D.Tournament) (h : Chain.Acyclic D.step)
    [NeZero n] (card : D.order = n) : D.Isomorphic (upper n) :=
  D.transitive_iso_upper t ((D.tournament_transitive_iff t).mpr h) card

theorem transitive_degrees [Fintype V] [Fintype E] [DecidableEq V]
    (t : D.Tournament) (h : D.Transitive) :
    Function.Injective D.outDegree ∧ Function.Injective D.inDegree := by
  classical
  have less (x y : V) (a : D.Arc x y) : D.outDegree y < D.outDegree x := by
    rw [D.out_card h.1,D.out_card h.1]
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,h.2.2 _ _ _ a (mem_filter.mp hz).2⟩,?_⟩
    intro bad
    have loop := (mem_filter.mp (bad (mem_filter.mpr ⟨mem_univ y,a⟩))).2
    exact h.2.1 y y loop loop
  have inj : Function.Injective D.outDegree := by
    intro x y eq
    by_contra ne
    rcases D.comparable t x y ne with a|a
    · exact (less x y a).ne eq.symm
    · exact (less y x a).ne eq
  refine ⟨inj,fun x y eq => inj ?_⟩
  have a := D.tournament_degree t x
  have b := D.tournament_degree t y
  omega

theorem figure147 : (upper 3).Tournament ∧ ¬(upper 3).Strong ∧
    Chain.Acyclic (upper 3).step ∧ ¬(upper 3).Bipartite := by
  have a := upper_acyclic 3
  refine ⟨upper_tournament 3,fun s => (upper 3).acyclic_iff.mp a 0 1
    ((upper_arc 3 _ _).mpr (by decide)) (s _ _),a,?_⟩
  rintro ⟨f,_,h⟩
  have inj : Function.Injective f := fun x y eq => by_contra fun ne =>
    h x y ((upper_tournament 3).2 x y ne) eq
  have q := Fintype.card_le_of_injective f inj
  simp at q

end Xu.DGraph
