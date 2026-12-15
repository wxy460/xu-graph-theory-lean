import XuGraph.Chapter02.Computation.VisitOrder

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}

def chosen (y : Word) (n i : ℕ) := pick n (cell y n i)

def ticket (n : ℕ) (t : ℕ → ℕ) := grid n n (fun i j => j = t i)

@[simp] theorem ticket_length (n : ℕ) (t : ℕ → ℕ) : (ticket n t).length = n*n :=
  grid_length _ _ _

theorem chosen_ticket {t : ℕ → ℕ} (d : Permutes n t) (hi : i < n) :
    chosen (ticket n t) n i = t i :=
  pick_spec (d.1 i hi) fun _ hj => grid_cell (R := fun a b => b = t a) hi hj

theorem Calc.chosenAt (h : Calc Γ f) (l : Num Γ u) (i : Num Γ v) :
    Num Γ (fun x => chosen (f x) (u x) (v x)) := by
  apply l.pickOf (R := fun x => cell (f x) (u x) (v x))
  intro B Δ r e j hj _
  exact (h.up e).cellAt (l.up e) (i.up e) hj

theorem Calc.permutes (h : Calc Γ f) (l : Num Γ u) :
    Test Γ (fun x => Permutes (u x) (chosen (f x) (u x))) := by
  refine Test.and ?_ ?_
  · apply l.ball (R := fun x i => chosen (f x) (u x) i < u x)
    intro B Δ r e i hi _
    exact ((h.up e).chosenAt (l.up e) hi).lt (l.up e)
  apply l.ball₂ l (R := fun x i j => chosen (f x) (u x) i = chosen (f x) (u x) j → i = j)
  intro B Δ r e i j hi hj _ _
  exact (((h.up e).chosenAt (l.up e) hi).equal
    ((h.up e).chosenAt (l.up e) hj)).imp (hi.equal hj)

theorem ticket_ok {t : ℕ → ℕ} (d : Permutes n t) :
    Permutes n (chosen (ticket n t) n) := by
  refine ⟨fun i hi => ?_,fun i hi j hj => ?_⟩
  · rw [chosen_ticket d hi];exact d.1 i hi
  rw [chosen_ticket d hi,chosen_ticket d hj]
  exact d.2 _ hi _ hj

def HamiltonCheck (x y : Word) :=
  let n := root x.length
  let p := chosen y n
  3 ≤ n ∧ GraphBits x n ∧ Permutes n p ∧
    ∀ i < n, cell x n (p i) (p (forward n i))

theorem hamilton_algorithm (a : Calc Γ f) (b : Calc Γ g) :
    Test Γ (fun x => HamiltonCheck (f x) (g x)) := by
  have l := a.length.rootOf
  refine ((Num.const 3).le l).and ((a.graph l).and ((b.permutes l).and ?_))
  apply l.ball (R := fun x i =>
    let n := root (f x).length
    cell (f x) n (chosen (g x) n i) (chosen (g x) n (forward n i)))
  intro B Δ r e i hi _
  have c := l.up e
  exact (a.up e).cellAt c ((b.up e).chosenAt c hi) ((b.up e).chosenAt c (c.forwardOf hi))

open Salesman

theorem hamilton_correct (x : Word) :
    x ∈ hamiltonLanguage ↔ ∃ y : Word, y.length = x.length ∧ HamiltonCheck x y := by
  constructor
  · rintro ⟨n,m,G,s,rfl,a⟩
    have low : 3 ≤ Fintype.card (Fin n) := by
      obtain ⟨z,p,b⟩ := a
      exact (G.simple_cycle_lower s p b.1).trans_eq b.length_eq
    obtain ⟨z,xs,h,k⟩ := (hamilton_orders low).mp a
    obtain ⟨t,d,p⟩ := order_of_visits h
    have q := (order_adj (R := G.Adj) (S := cell (encodeGraph G) n)
      (fun u v => (graph_cell G u v).symm) h p).mp k
    rw [Fintype.card_fin] at low
    refine ⟨ticket n t,by simp,?_⟩
    simp only [HamiltonCheck,graph_length,root_square]
    refine ⟨low,graphBits_iff.mpr ⟨m,G,s,rfl⟩,ticket_ok d,fun i hi => ?_⟩
    rw [chosen_ticket d hi,chosen_ticket d (forward_lt (by omega) i)]
    exact q i hi
  rintro ⟨y,_,c⟩
  let n := root x.length
  obtain ⟨low,valid,h,k⟩ := c
  obtain ⟨m,G,s,e⟩ := graphBits_iff.mp valid
  obtain ⟨z,xs,j,p⟩ := visits_of_order (by omega) h
  refine ⟨n,m,G,s,e,(hamilton_orders (by rw [Fintype.card_fin];exact low)).mpr ⟨z,xs,j,?_⟩⟩
  exact (order_adj (R := G.Adj) (S := cell x n)
    (by intro a b;exact ((congrArg (fun w => cell w n a.val b.val) e).symm.to_iff.trans
      (graph_cell G a b)).symm) j p).mpr k

theorem hamilton_np : NP hamiltonLanguage :=
  np_of_check X HamiltonCheck (fun h l => hamilton_algorithm h l)
    (by simpa only [eval_X] using hamilton_correct)


end

end Xu.Complexity.Stack
