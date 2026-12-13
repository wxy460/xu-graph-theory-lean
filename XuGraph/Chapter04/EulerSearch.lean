import XuGraph.Chapter04.LastEntrance

namespace Xu.DGraph
open Finset
variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] (D : DGraph V E)
    (T : Finset E) (es : List E)

def incomingChoice (x : V) (l : List E) (e : E) : Bool :=
  decide (D.head e = x ∧ e ∉ l ∧ (e ∈ T → ∀ a, D.head a = x → a ∉ T → a ∈ l))

def prependIn : ℕ → V → List E → List E
  | 0, _, l => l
  | n+1,x,l =>
    match es.find? (D.incomingChoice T x l) with
    | none => l
    | some e => prependIn n (D.tail e) (e :: l)

def eulerSearch (r : V) := D.prependIn T es (Fintype.card E) r []

theorem no_choice (all : ∀ e, e ∈ es) (x : V) (l : List E)
    (stop : es.find? (D.incomingChoice T x l) = none) : D.AllIn l x := by
  have no (e : E) := List.find?_eq_none.mp stop e (all e)
  simp only [incomingChoice,decide_eq_true_eq] at no
  have outside (a : E) (h : D.head a = x) (m : a ∉ T) : a ∈ l := by
    by_contra n
    exact no a ⟨h,n,fun t => (m t).elim⟩
  intro a h
  by_contra n
  exact no a ⟨h,n,fun _ => outside⟩

theorem prepend_spec (all : ∀ e, e ∈ es) (n : ℕ) {x r : V}
    (p : D.DirectedWalk x r) (ok : D.LastEntrance T p.edges)
    (fuel : Fintype.card E ≤ n + p.length) :
    ∃ y, ∃ q : D.DirectedWalk y r, q.edges = D.prependIn T es n x p.edges ∧
      D.LastEntrance T q.edges ∧ D.AllIn q.edges y := by
  induction n generalizing x with
  | zero =>
    refine ⟨x,p,rfl,ok,?_⟩
    intro a _
    by_contra n
    have le := (List.nodup_cons.mpr ⟨n,D.entrance_nodup ok⟩).length_le_card
    rw [List.length_cons] at le
    unfold Chain.length at fuel
    omega
  | succ n ih =>
    rw [prependIn]
    cases h : es.find? (D.incomingChoice T x p.edges) with
    | none => exact ⟨x,p,rfl,ok,D.no_choice T es all _ _ h⟩
    | some e =>
      have c := List.find?_some h
      simp only [incomingChoice,decide_eq_true_eq] at c
      let q : D.DirectedWalk (D.tail e) r := .cons e (y := x) (Prod.ext rfl c.1) p
      exact ih q ⟨c.2.1,by rw [c.1];exact c.2.2,ok⟩ (by
        simp only [q,Chain.length,Chain.edges,List.length_cons] at fuel ⊢; omega)

theorem search_correct [Fintype V] (all : ∀ e, e ∈ es) (r : V)
    (b : D.Balanced) (tree : D.SpanningOutTree r T) :
    ∃ p : D.DirectedWalk r r, p.edges = D.eulerSearch T es r ∧ p.EulerCircuit := by
  obtain ⟨x,p,e,h,s⟩ := D.prepend_spec T es all (Fintype.card E)
    (Chain.nil (R := D.step) r) trivial (by simp [Chain.length,Chain.edges])
  have ok := D.edmonds_johnson_circuit b tree p h s
  have eq : x = r := ok.1
  subst x
  exact ⟨p,e,ok⟩

omit [Fintype E] [DecidableEq E] in
theorem by_rank [Fintype V] (r : V) (rank : V → ℕ)
    (rise : ∀ i ∈ T, rank (D.tail i) < rank (D.head i))
    (root : ∀ i ∈ T, D.head i ≠ r)
    (one : ∀ y, y ≠ r → ∃ i, i ∈ T ∧ D.head i = y ∧ ∀ j ∈ T, D.head j = y → j = i) :
    D.SpanningOutTree r T := by
  rw [SpanningOutTree,out_tree_degrees]
  refine ⟨acyclic_of_order _ rank ?_,?_,?_⟩
  · rintro _ _ ⟨e,h⟩
    have eq : D.ends e.val = _ := h
    simpa only [head,tail,eq] using rise e.val e.property
  · apply Nat.eq_zero_of_not_pos
    intro m
    obtain ⟨i,h⟩ := (in_positive_iff _ _).mp m
    exact root _ i.property h
  intro y n
  obtain ⟨i,m,h,u⟩ := one y n
  exact (D.one_incoming T _).mpr ⟨i,⟨m,h⟩,fun j a => u j a.1 a.2⟩

end Xu.DGraph
