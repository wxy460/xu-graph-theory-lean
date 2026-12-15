import XuGraph.Chapter02.Computation.BooleanMatrix

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}

def assignment (y : Word) : Valuation := fun i => bit (y[i]? = some true)

def SATCheck (x y : Word) :=
  let n := field x 0
  let m := field x 1
  let a := positiveTable x n m
  let b := negativeTable x n m
  TableFormat x n m a b ∧ Satisfied n m (readTable a b m) (assignment y)

theorem Calc.positiveOf (c : Calc Γ f) (hn : Num Γ u) (hm : Num Γ v) :
    Calc Γ (fun x => positiveTable (f x) (u x) (v x)) :=
  ((c.drop hn.succ).drop hm.succ).take (hn.mul hm)

theorem Calc.negativeOf (c : Calc Γ f) (hn : Num Γ u) (hm : Num Γ v) :
    Calc Γ (fun x => negativeTable (f x) (u x) (v x)) :=
  ((c.drop hn.succ).drop hm.succ).drop (hn.mul hm)

theorem Calc.formatOf {a b : A → Word} (c : Calc Γ f) (hn : Num Γ u) (hm : Num Γ v)
    (r : Calc Γ a) (s : Calc Γ b) :
    Test Γ (fun x => TableFormat (f x) (u x) (v x) (a x) (b x)) :=
  (r.length.equal (hn.mul hm)).and ((s.length.equal (hn.mul hm)).and
    ((hn.packCNFOf hm r s).equal c))

theorem sat_algorithm (x : Calc Γ f) (y : Calc Γ g) :
    Test Γ (fun a => SATCheck (f a) (g a)) := by
  let l := fun i a => field (f a) i
  let p := fun a => positiveTable (f a) (l 0 a) (l 1 a)
  let d := fun a => negativeTable (f a) (l 0 a) (l 1 a)
  have n := x.fieldAt (.const 0)
  have m := x.fieldAt (.const 1)
  have r := x.positiveOf n m
  have s := x.negativeOf n m
  apply (x.formatOf n m r s).and
  apply n.ball (R := fun a i => ∃ j < l 1 a, readTable (p a) (d a) (l 1 a) i j (assignment (g a) j))
  intro B Δ t e i hi _
  apply (m.up e).bex (R := fun a j =>
    readTable (p (t a)) (d (t a)) (l 1 (t a)) (i a) j (assignment (g (t a)) j))
  intro C Θ z u j hj _
  have b := e.trans u
  apply (((y.up b).bitAt hj).ite ((r.up b).cellAt (m.up b) (hi.up u) hj)
    ((s.up b).cellAt (m.up b) (hi.up u) hj)).eq
  intro a
  simp only [readTable,assignment,bit_true,p,d,l]

theorem sat_correct (x : Word) :
    x ∈ cnfLanguage ↔ ∃ y : Word, y.length = x.length ∧ SATCheck x y := by
  rw [cnf_iff]
  constructor
  · rintro ⟨t,w,d⟩
    have l := (unpack_CNF t).2.2.2.2
    refine ⟨fill x.length w,len_fill _ _,t,fun i hi => ?_⟩
    obtain ⟨j,hj,h⟩ := d _ hi
    refine ⟨j,hj,?_⟩
    have e : assignment (fill x.length w) j = w j := by
      rw [assignment,fill_get,if_pos (hj.trans_le l)]
      cases w j <;> simp
    rw [e]
    exact h
  rintro ⟨y,_,t,h⟩
  exact ⟨t,assignment y,h⟩

theorem sat_np : NP cnfLanguage := by
  apply np_of_check X SATCheck sat_algorithm
  simpa only [eval_X] using sat_correct

theorem cook_levin : NPComplete cnfLanguage := ⟨sat_np,cnf_hard⟩

end

end Xu.Complexity.Stack
