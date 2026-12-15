import XuGraph.Chapter02.Computation.Certificates

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}

abbrev Valuation := ℕ → Bool

abbrev Literals (A : Type) := A → ℕ → ℕ → Bool → Prop

def Satisfied (n m : ℕ) (L : ℕ → ℕ → Bool → Prop) (w : Valuation) :=
  ∀ i < n, ∃ j < m, L i j (w j)

def Query (Γ : Context A) (L : Literals A) :=
  ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r),
    Num Δ Δ.size → ∀ {i j : B → ℕ}, Num Δ i → Num Δ j → ∀ b : Bool,
      Test Δ (fun y => L (r y) (i y) (j y) b)

def Clauses (Γ : Context A) (F : A → Valuation → Prop) :=
  ∃ (p q : Polynomial ℕ) (L : Literals A), Query Γ L ∧
    ∀ x w, F x w ↔ Satisfied (p.eval (Γ.size x)) (q.eval (Γ.size x)) (L x) w

theorem Clauses.eq (h : Clauses Γ F) (e : ∀ x w, F x w ↔ G x w) :
    Clauses Γ G := by
  obtain ⟨p,q,L,a,d⟩ := h
  exact ⟨p,q,L,a,fun x w => (e x w).symm.trans (d x w)⟩

theorem Clauses.up (h : Clauses Γ F) (l : Lift Γ Δ r) :
    Clauses Δ (fun y w => F (r y) w) := by
  obtain ⟨p,q,L,a,d⟩ := h
  refine ⟨p,q,fun y => L (r y),?_,fun y w => ?_⟩
  · intro C Λ t e
    exact a (l.trans e)
  rw [l.size]
  exact d _ _

theorem Test.clauses (h : Test Γ P) : Clauses Γ (fun x _ => P x) := by
  refine ⟨1,1,fun x _ _ _ => P x,?_,?_⟩
  · intro B Δ r e _ i j _ _ _
    exact h.up e
  simp [Satisfied]

theorem Num.literal (h : Num Γ u) (b : Bool) : Clauses Γ (fun x w => w (u x) = b) := by
  obtain ⟨q,bound⟩ := h.bound
  refine ⟨1,q+1,fun x _ j a => j = u x ∧ a = b,?_,fun x w => ?_⟩
  · intro B Δ r e _ i j _ hj a
    exact (hj.equal (h.up e)).and (.const (a = b))
  simp [Satisfied,bound x]

def unionRows (c m n : ℕ) (L K : ℕ → ℕ → Bool → Prop) (i j : ℕ) (b : Bool) :=
  if i < c then j < m ∧ L i j b else j < n ∧ K (i-c) j b

theorem union_sat {L K : ℕ → ℕ → Bool → Prop} {w : Valuation} :
    Satisfied i m L w ∧ Satisfied j n K w ↔
      Satisfied (i+j) (m+n) (unionRows i m n L K) w := by
  constructor
  · rintro ⟨a,b⟩ c hc
    by_cases e : c < i
    · obtain ⟨v,hv,d⟩ := a c e
      exact ⟨v,by omega,by rw [unionRows,if_pos e];exact ⟨hv,d⟩⟩
    obtain ⟨v,hv,d⟩ := b (c-i) (by omega)
    exact ⟨v,by omega,by rw [unionRows,if_neg e];exact ⟨hv,d⟩⟩
  intro a
  constructor
  · intro c hc
    obtain ⟨v,_,d⟩ := a c (by omega)
    rw [unionRows,if_pos hc] at d
    exact ⟨v,d⟩
  intro c hc
  obtain ⟨v,_,d⟩ := a (i+c) (by omega)
  rw [unionRows,if_neg (by omega),Nat.add_sub_cancel_left] at d
  exact ⟨v,d⟩

theorem Clauses.and (h : Clauses Γ F) (k : Clauses Γ G) : Clauses Γ (fun x w => F x w ∧ G x w) := by
  obtain ⟨p,q,L,a,d⟩ := h
  obtain ⟨s,t,K,b,e⟩ := k
  refine ⟨p+s,q+t,fun x => unionRows (p.eval (Γ.size x)) (q.eval (Γ.size x)) (t.eval (Γ.size x))
    (L x) (K x),?_,fun x w => ?_⟩
  · intro B Δ r l z i j hi hj c
    have u := z.eq l.size
    exact (hi.lt (u.poly p)).ite ((hj.lt (u.poly q)).and (a l z hi hj c))
      ((hj.lt (u.poly t)).and (b l z (hi.sub (u.poly p)) hj c))
  simp only [d,e,eval_add,eval_add]
  exact union_sat

def productRows (c m n : ℕ) (L K : ℕ → ℕ → Bool → Prop) (i j : ℕ) (b : Bool) :=
  (j < m ∧ L (i/c) j b) ∨ (j < n ∧ K (i%c) j b)

theorem product_sat {L K : ℕ → ℕ → Bool → Prop} {w : Valuation} :
    Satisfied i m L w ∨ Satisfied j n K w ↔
      Satisfied (i*j) (m+n) (productRows j m n L K) w := by
  constructor
  · intro h c hc
    have pos : 0 < j := Nat.pos_of_ne_zero (by intro q;simp [q] at hc)
    rcases h with a|b
    · obtain ⟨v,hv,d⟩ := a (c/j) ((Nat.div_lt_iff_lt_mul pos).mpr hc)
      exact ⟨v,by omega,.inl ⟨hv,d⟩⟩
    obtain ⟨v,hv,d⟩ := b (c%j) (Nat.mod_lt _ pos)
    exact ⟨v,by omega,.inr ⟨hv,d⟩⟩
  intro h
  by_cases l : Satisfied i m L w
  · exact .inl l
  right
  unfold Satisfied at l
  obtain ⟨a,ne⟩ := not_forall.mp l
  obtain ⟨ha,no⟩ := Classical.not_imp.mp ne
  intro b hb
  have p : 0 < j := lt_of_le_of_lt (Nat.zero_le _) hb
  have lt : a*j + b < i*j := by
    have := Nat.mul_le_mul_right j ha
    rw [Nat.succ_mul] at this
    omega
  obtain ⟨v,_,d⟩ := h _ lt
  rw [productRows,Nat.mul_comm a,Nat.mul_add_div p,Nat.div_eq_of_lt hb,
    Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hb] at d
  exact ⟨v,d.resolve_left fun s => no ⟨v,s⟩⟩

theorem Clauses.or (h : Clauses Γ F) (k : Clauses Γ G) : Clauses Γ (fun x w => F x w ∨ G x w) := by
  obtain ⟨p,q,L,a,d⟩ := h
  obtain ⟨s,t,K,b,e⟩ := k
  refine ⟨p*s,q+t,fun x => productRows (s.eval (Γ.size x)) (q.eval (Γ.size x)) (t.eval (Γ.size x))
    (L x) (K x),?_,fun x w => ?_⟩
  · intro B Δ r l z i j hi hj c
    have u := z.eq l.size
    exact ((hj.lt (u.poly q)).and (a l z (hi.div (u.poly s)) hj c)).or
      ((hj.lt (u.poly t)).and (b l z (hi.mod (u.poly s)) hj c))
  simp only [d,e,eval_mul,eval_add]
  exact product_sat


end

end Xu.Complexity.Stack
