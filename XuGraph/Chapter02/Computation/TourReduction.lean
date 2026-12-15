import XuGraph.Chapter02.Computation.TourCheck

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

open Salesman

theorem encoded_tour (d : Fin n → Fin n → ℕ) (k : ℕ) :
    encodeCosts n d k ∈ salesmanLanguage ↔
    3 ≤ n ∧ Distances d ∧ ∃ x l, Visits x l ∧ via d x l x ≤ k := by
  refine ⟨?_,fun ⟨a,t,p⟩ => ⟨n,d,k,a,t,rfl,p⟩⟩
  rintro ⟨m,d',b,h,t,e,p⟩
  obtain ⟨o,c,w⟩ := read_costs d k
  obtain ⟨o',c',w'⟩ := read_costs d' b
  rw [e] at o' c' w'
  obtain rfl := o.symm.trans o'
  obtain rfl := c.symm.trans c'
  have eq : d = d' := funext fun i => funext fun j => (w i j).symm.trans (w' i j)
  subst d'
  exact ⟨h,t,p⟩

theorem empty_no_tour : [] ∉ salesmanLanguage := by
  rintro ⟨n,d,k,_,_,h,_⟩
  have := congrArg List.length h
  simp [encodeCosts] at this

def oneTwo (w : Word) (n i j : ℕ) : ℕ :=
  if i = j then 0 else if cell w n i j then 1 else 2

def toCosts (w : Word) :=
  let n := root w.length
  if 3 ≤ n ∧ GraphBits w n then costString n (oneTwo w n) n else []

theorem toCosts_time : PolyTime toCosts := by
  have q := input.length.rootOf
  have a := q.costStringOf q (D := fun x => oneTwo x (root x.length)) (by
    intro B Δ r e i j hi hj
    exact (hi.equal hj).choose (.const 0)
      (((input.up e).cellAt (q.up e) hi hj).choose (.const 1) (.const 2)))
  exact Calc.machine ((((Num.const 3).le q).and (input.graph q)).branch a Calc.nil)

theorem penalty_string (G : UGraph (Fin n) (Fin m)) :
    encodeCosts n (penalty G 1) n = costString n (oneTwo (encodeGraph G) n) n := by
  apply cost_string
  intro a b
  simp [penalty,oneTwo,graph_cell,Fin.val_inj]

theorem toCosts_correct (w : Word) :
    w ∈ hamiltonLanguage ↔ toCosts w ∈ salesmanLanguage := by
  rw [← one_two]
  constructor
  · rintro ⟨n,m,G,s,h,rfl,p⟩
    have v : GraphBits (encodeGraph G) n := graphBits_iff.mpr ⟨m,G,s,rfl⟩
    simp only [toCosts,graph_length,root_square,if_pos (And.intro h v),← penalty_string]
    exact (encoded_tour _ _).mpr ⟨h,penalty_metric _,p⟩
  intro a
  by_cases k : 3 ≤ root w.length ∧ GraphBits w (root w.length)
  · simp only [toCosts,if_pos k] at a
    obtain ⟨m,G,s,e⟩ := graphBits_iff.mp k.2
    have t : oneTwo w (root w.length) = oneTwo (encodeGraph G) (root w.length) :=
      congrArg (fun z => oneTwo z (root w.length)) e.symm
    rw [t,← penalty_string] at a
    exact ⟨_,m,G,s,k.1,e,((encoded_tour _ _).mp a).2.2⟩
  simp only [toCosts,if_neg k] at a
  exact (empty_no_tour a).elim

theorem hamilton_to_salesman : Reduces hamiltonLanguage salesmanLanguage :=
  ⟨toCosts,toCosts_time,toCosts_correct⟩

theorem salesman_of_hamilton (h : HamiltonNPComplete) : SalesmanNPComplete :=
  ⟨salesman_np,fun L a => (h.2 L a).trans hamilton_to_salesman⟩


end

end Xu.Complexity.Stack
