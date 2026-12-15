import XuGraph.Chapter02.Computation.Records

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

abbrev Stream := ℕ → Option Bool

def See (Γ : Context A) (s : A → Valuation → Stream) :=
  ∀ {B : Type} {Δ : Context B} {r : B → A} (_ : Lift Γ Δ r) {i : B → ℕ}, Num Δ i →
    Obs Δ (fun y w => s (r y) w (i y))

def Describes (Γ : Context A) (R : A → Word → Prop) :=
  ∃ (F : A → Valuation → Prop) (s : A → Valuation → Stream) (l : A → ℕ),
    Clauses Γ F ∧ See Γ s ∧ Num Γ l ∧
    (∀ x w, F x w → ∃ z, R x z ∧ z.length ≤ l x ∧ ∀ i, s x w i = z[i]?) ∧
    ∀ x z, R x z → ∃ w, F x w ∧ ∀ i, s x w i = z[i]?

def Image (R : A → Word → Prop) (f : Word → Word) (x : A) (z : Word) :=
  ∃ y, R x y ∧ f y = z

def source (q : Polynomial ℕ) (x z : Word) :=
  ∃ y : Word, y.length = q.eval x.length ∧ x ++ y = z

def fill (n : ℕ) (w : Valuation) : Word := (List.range n).map w

@[simp] theorem len_fill (n : ℕ) (w : Valuation) : (fill n w).length = n := by simp [fill]

theorem fill_get (n : ℕ) (w : Valuation) (i : ℕ) :
    (fill n w)[i]? = if i < n then some (w i) else none := by
  split
  · rename_i h
    simp [fill,List.getElem?_range h]
  exact List.getElem?_eq_none (by simp_all)

theorem fill_all (z : Word) : ∃ w, fill z.length w = z := by
  refine ⟨fun i => z[i]?.getD false,word_ext (by simp) ?_⟩
  intro i hi
  rw [len_fill] at hi
  simp [hi,fill]

theorem Calc.observe (h : Calc Γ f) (a : Num Γ u) :
    Obs Γ (fun x _ => (f x)[u x]?) := by
  apply ((a.lt h.length).localTest.choose
    ((h.bitAt a).localTest.choose (.const (some true)) (.const (some false)))
    (.const none)).eq
  intro x w
  by_cases l : u x < (f x).length
  · rw [if_pos l,List.getElem?_eq_getElem l]
    cases (f x)[u x] <;> simp
  rw [if_neg l,List.getElem?_eq_none (by omega)]

theorem certificate_source (q : Polynomial ℕ) : Describes original (source q) := by
  refine ⟨fun _ _ => True,fun x w i => (x ++ fill (q.eval x.length) w)[i]?,
    fun x => x.length + q.eval x.length,(Local.const True).pos,?_,
    input.length.add (input.length.poly q),?_,?_⟩
  · intro B Δ r e i a
    have h := input.up e
    have k := a.sub h.length
    apply ((a.lt h.length).localTest.choose (h.observe a)
      ((k.lt (h.length.poly q)).localTest.choose (k.probe.map some) (.const none))).eq
    intro y w
    by_cases t : i y < (r y).length
    · exact (if_pos t).trans (List.getElem?_append_left t).symm
    simp only [id,if_neg t,List.getElem?_append_right (le_of_not_gt t),fill_get]
  · intro x w _
    exact ⟨_,⟨_,len_fill _ w,rfl⟩,by simp,fun _ => rfl⟩
  · rintro x _ ⟨y,hy,rfl⟩
    obtain ⟨w,t⟩ := fill_all y
    exact ⟨w,trivial,fun i => by simp only [← hy,t]⟩

theorem Describes.eq {R S : A → Word → Prop} (h : Describes Γ R)
    (e : ∀ x z, R x z ↔ S x z) : Describes Γ S :=
  (funext fun x => funext fun z => propext (e x z)) ▸ h

theorem Describes.accept {R : A → Word → Prop} (h : Describes Γ R) :
    ∃ F, Clauses Γ F ∧ ∀ x, R x [true] ↔ ∃ w, F x w := by
  obtain ⟨F,s,l,c,o,_,a,b⟩ := h
  have id' : Lift Γ Γ id := ⟨fun _ => rfl,id,by intros;rfl⟩
  refine ⟨_,c.and (((o id' (.const 0) (some true)).and (o id' (.const 1) none)).pos),fun x => ?_⟩
  constructor
  · intro d
    obtain ⟨w,hv,t⟩ := b x _ d
    exact ⟨w,hv,t 0,t 1⟩
  rintro ⟨w,hv,t,u⟩
  change s x w 0 = some true at t
  change s x w 1 = none at u
  obtain ⟨z,hz,_,r⟩ := a x w hv
  rw [r] at t u
  have : z = [true] := by
    match z with
    | [] => simp at t
    | [_] => simp_all
    | _::_::_ => simp at u
  exact this ▸ hz

end

end Xu.Complexity.Stack
