import XuGraph.Chapter02.Computation.Clauses

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}

def bindIndex (r : B → A) (u : A → ℕ) (x : Pair (fun y => u (r y))) : Pair u :=
  ⟨(r x.val.1,x.val.2),x.property⟩

def Lift.bind (e : Lift Γ Δ r) (h : Num Γ u) :
    Lift (inner h) (inner (h.up e)) (bindIndex r u) where
  size y := e.size y.val.1
  addr := Option.map e.addr
  read := by
    rintro (_|k) y
    · rfl
    exact e.read k y.val.1

def AnyPair (u : A → ℕ) (R : Pair u → Prop) (x : A) :=
  ∃ j, ∃ hj : j < u x, R ⟨(x,j),hj⟩

theorem Num.anyPair (l : Num Γ u) {R : Pair u → Prop} (h : Test (inner l) R) :
    Test Γ (AnyPair u R) := by
  let F (x : A) (i : ℕ) := if hi : i < u x then if R ⟨(x,i),hi⟩ then [true] else [] else []
  have t := l.collect (F := F) (by
    apply (h.branch (Calc.const [true]) (Calc.const [])).eq
    rintro ⟨⟨x,i⟩,hi⟩
    simp only [F,dif_pos hi])
  apply t.nilTest.not.eq
  intro x
  simp only [List.flatMap_eq_nil_iff,List.mem_range,F,AnyPair]
  constructor
  · intro a
    by_contra e
    apply a
    intro i hi
    rw [dif_pos hi,if_neg (fun b => e ⟨i,hi,b⟩)]
  rintro ⟨i,hi,b⟩ a
  have c := a i hi
  rw [dif_pos hi,if_pos b] at c
  contradiction

def grouped (u : A → ℕ) (c m : A → ℕ) (L : Literals (Pair u)) : Literals A :=
  fun x i j b => u x ≤ i / c x ∨ ∃ l, ∃ hl : l < u x,
    l = i / c x ∧ j < m x ∧ L ⟨(x,l),hl⟩ (i % c x) j b

theorem grouped_sat {L : Literals (Pair u)} {c m : A → ℕ} {x : A} {w : Valuation}
    (a : u x ≤ n) :
    (∀ i, ∀ hi : i < u x, Satisfied (c x) (m x) (L ⟨(x,i),hi⟩) w) ↔
      Satisfied (n * c x) (m x + 1) (grouped u c m L x) w := by
  constructor
  · intro h i hi
    by_cases d : u x ≤ i / c x
    · exact ⟨0,Nat.succ_pos _,.inl d⟩
    have pos : 0 < c x := Nat.pos_of_ne_zero (by intro e;simp [e] at hi)
    obtain ⟨j,hj,b⟩ := h _ (lt_of_not_ge d) (i % c x) (Nat.mod_lt _ pos)
    exact ⟨j,by omega,.inr ⟨_,lt_of_not_ge d,rfl,hj,b⟩⟩
  intro h i hi j hj
  have pos : 0 < c x := by omega
  have lt : i * c x + j < n * c x := by
    have l := Nat.mul_le_mul_right (c x) (hi.trans_le a)
    rw [Nat.succ_mul] at l
    omega
  obtain ⟨v,_,b⟩ := h _ lt
  rw [grouped,Nat.mul_comm i,Nat.mul_add_div pos,Nat.div_eq_of_lt hj,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hj] at b
  obtain ⟨l,hl,rfl,hv,e⟩ := b.resolve_left hi.not_ge
  exact ⟨v,hv,e⟩

theorem grouped_query {L : Literals (Pair u)} (h : Num Γ u) (a : Query (inner h) L) :
    Query Γ (grouped u (fun x => p.eval (Γ.size x)) (fun x => q.eval (Γ.size x)) L) := by
  intro B Δ r e z i j hi hj b
  have c := (z.eq e.size).poly p
  have m := (z.eq e.size).poly q
  have y := h.up e
  let R (v : Pair (fun y => u (r y))) :=
    v.val.2 = i v.val.1 / p.eval (Γ.size (r v.val.1)) ∧
      j v.val.1 < q.eval (Γ.size (r v.val.1)) ∧
      L (bindIndex r u v) (i v.val.1 % p.eval (Γ.size (r v.val.1))) (j v.val.1) b
  apply (y.le (hi.div c)).or
  apply y.anyPair (R := R)
  have k := inside y
  exact ((index y).equal ((hi.div c).up k)).and (((hj.lt m).up k).and
    (a (e.bind h) (z.up k) ((hi.mod c).up k) (hj.up k) b))

theorem Num.allClauses {R : A → ℕ → Valuation → Prop} (l : Num Γ u)
    (h : ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {j : B → ℕ},
      Num Δ j → (∀ y, j y < u (r y)) → Clauses Δ (fun y w => R (r y) (j y) w)) :
    Clauses Γ (fun x w => ∀ j < u x, R x j w) := by
  obtain ⟨p,q,L,a,d⟩ := h (inside l) (index l) fun y => y.property
  obtain ⟨s,t⟩ := l.bound
  refine ⟨s*p,q+1,_,grouped_query (p := p) (q := q) l a,fun x w => ?_⟩
  simp only [eval_mul,eval_add,eval_one]
  apply Iff.trans _ (grouped_sat (L := L) (c := fun z => p.eval (Γ.size z))
    (m := fun z => q.eval (Γ.size z)) (t x))
  exact forall_congr' fun j => forall_congr' fun hj => d ⟨(x,j),hj⟩ w


end

end Xu.Complexity.Stack
