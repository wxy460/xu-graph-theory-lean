import XuGraph.Chapter03.FaryHeight

namespace Xu.Fary
open Set
noncomputable section
variable {V : Type*} {A : V → V → Prop} {P Q : V → ℂ} {S : Set V} {x v : V} {e : Sym2 V} {t : ℂ}

def Span (A : V → V → Prop) (P : V → ℂ) (S : Set V) (e : Sym2 V) (t : ℂ) :=
  ∃ a ∈ S, ∃ b ∈ S, A a b ∧ e = s(a,b) ∧ Inside (P a) (P b) t

def Visible (A : V → V → Prop) (P : V → ℂ) (S : Set V) (v : V) :=
  ∀ a ∈ S, ∀ b ∈ S, A a b → Sees (P a) (P b) (P v)

structure Plot (A : V → V → Prop) (P : V → ℂ) (S : Set V) : Prop where
  inj : Horizontal P S
  clean : ∀ e v, v ∈ S → ¬ Span A P S e (P v)
  apart : ∀ e f t, Span A P S e t → Span A P S f t → e = f

theorem lift_span (sym : Symmetric A) (l : ¬A x x) (m : EqOn Q P S)
    (h : Span A Q (insert x S) e t) : Span A P S e t ∨
    ∃ a ∈ S, A x a ∧ e = s(x,a) ∧ Inside (P a) (Q x) t := by
  obtain ⟨a,i,b,j,u,rfl,g⟩ := h
  rcases i with rfl|i <;> rcases j with rfl|j
  · contradiction
  · rw [m j] at g
    exact .inr ⟨_,j,u,rfl,g.symm⟩
  · rw [m i] at g
    exact .inr ⟨_,i,sym u,Sym2.eq_swap,g⟩
  rw [m i,m j] at g
  exact .inl ⟨_,i,_,j,u,rfl,g⟩

theorem Inside.not_end {a b : ℂ} (h : Inside a b b) (j : level 0 a < level 0 b) : False := by
  obtain ⟨s,_,k,r⟩ := h
  have l := congrArg (level 0) r
  rw [line_value] at l
  linarith [mul_pos (sub_pos.mpr k) (sub_pos.mpr j)]

theorem add_horizontal (h : Horizontal P S) (m : EqOn Q P S)
    (k : ∀ v ∈ S, (Q x).re ≠ (P v).re) : Horizontal Q (insert x S) := by
  rintro a (rfl|i) b (rfl|j) w
  · rfl
  · rw [m j] at w;exact (k b j w).elim
  · rw [m i] at w;exact (k _ i w.symm).elim
  rw [m i,m j] at w
  exact h i j w

theorem Plot.add (h : Plot A P S) (sym : Symmetric A) (l : ¬A x x)
    (seen : ∀ v ∈ S, A x v → Visible A P S v)
    (m : EqOn Q P S) (k : ∀ v ∈ S, (Q x).re ≠ (P v).re)
    (w : Above P S (Q x)) : Plot A Q (insert x S) := by
  have no (a : Sym2 V) (v) (i : v ∈ S) (u : A x v) (t : ℂ)
      (g : Span A P S a t) (q : Inside (P v) (Q x) t) : False := by
    obtain ⟨a,j,b,b1,c,_,r⟩ := g
    exact w.apart q r (seen _ i u _ j _ b1 c)
  refine ⟨add_horizontal h.inj m k,?_,?_⟩
  · intro e v i g
    rcases lift_span sym l m g with prev|⟨a,j,_,_,r⟩
    · rcases i with rfl|i
      · obtain ⟨_,c,_,d,_,_,a⟩ := prev
        exact w.no_old c d a
      rw [m i] at prev
      exact h.clean e _ i prev
    rcases i with rfl|i
    · exact r.not_end (w.high _ j)
    rw [m i] at r
    exact w.avoid j i r
  intro e f t u v
  rcases lift_span sym l m u with u|⟨a,i,b,rfl,d⟩ <;>
    rcases lift_span sym l m v with v|⟨c,j,y,rfl,g⟩
  · exact h.apart _ _ _ u v
  · exact (no _ _ j y _ u g).elim
  · exact (no _ _ i b _ v d).elim
  rw [w.unique h.inj i j d g]

theorem visible_high (w : Above P S (Q x)) (m : EqOn Q P S) :
    Visible A Q (insert x S) x := by
  have le (a) (i : a ∈ insert x S) : level 0 (Q a) ≤ level 0 (Q x) := by
    rcases i with rfl|i
    · exact le_rfl
    rw [m i];exact (w.high a i).le
  exact fun _ i _ j _ => ⟨0,le _ i,le _ j⟩

theorem visible_old (sym : Symmetric A) (l : ¬A x x) (m : EqOn Q P S)
    (inj : Horizontal Q (insert x S)) (i : v ∈ S) (f : Visible A P S v)
    (o : ∀ a ∈ S, A x a → ((P a).re ≤ (P v).re ∧ (Q x).re ≤ (P v).re) ∨
      ((P v).re ≤ (P a).re ∧ (P v).re ≤ (Q x).re)) :
    Visible A Q (insert x S) v := by
  have eq {a} (j : a ∈ insert x S) : (Q a).re = (Q v).re → Q a = Q v :=
    fun r => congrArg Q (inj j (.inr i) r)
  have step {a} (j : a ∈ S) (k : A x a) : Sees (Q x) (Q a) (Q v) := by
    have q := o a j k
    rw [← m j,← m i] at q
    rcases q with ⟨p,r⟩|⟨p,r⟩
    · exact Sees.left r p (eq (.inl rfl)) (eq (.inr j))
    exact Sees.right r p (eq (.inl rfl)) (eq (.inr j))
  rintro a (rfl|j) b (rfl|k) u
  · contradiction
  · exact step k u
  · obtain ⟨t,r,y⟩ := step j (sym u)
    exact ⟨t,y,r⟩
  rw [m i,m j,m k]
  exact f a j b k u

end
end Xu.Fary
