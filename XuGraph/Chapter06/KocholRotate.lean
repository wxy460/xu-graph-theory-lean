import XuGraph.Chapter06.KocholWheel

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}

abbrev T := ZMod 3

def flag (f : V → Bool) (v : V) (a : T) := if f v then a else 0

def rim (p : Cables E → T) (i : Fin 5) := p (i,.inr 1) + p (i,.inr 2)

variable {P : Ports V} [Fintype V] [Fintype E] [DecidableEq V]
  {p : Cables E → T}

theorem balance (h : bd (wheel D P) p = 0) (i : Fin 5) (f : V → Bool) :
    (∑ e, (flag f (D.tail e) (p (i,.inl e)) - flag f (D.head e) (p (i,.inl e)))) +
      (flag f P.m (p (i,.inr 0)) + flag f P.a (p (i,.inr 1)) + flag f P.b (p (i,.inr 2))) -
      (flag f P.c (p (i-1,.inr 1)) + flag f P.d (p (i-1,.inr 2))) = 0 := by
  let q : Seats V → Bool := fun v => match v with
    | none => false
    | some (j,x) => if j = i then f x else false
  have a (j : Fin 5) (x : V) : q (some (j,x)) = true ↔ j=i ∧ f x = true := by
    by_cases w : j = i <;> simp [q,w]
  have e := transport q h true
  have h₀ : q none ≠ true := by simp [q]
  have k (j : Fin 5) : j+1=i ↔ j=i-1 := by rw [eq_sub_iff_add_eq]
  have m (b : Prop) [Decidable b] (x y : T) : (if b then x else 0) - (if b then y else 0) =
      if b then x-y else 0 := by split <;> simp
  have t3 (g : Fin 3 → T) : ∑ j, g j = g 0 + (g 1 + g 2) := by simp [Fin.sum_univ_succ]
  simp only [Fintype.sum_prod_type,Fintype.sum_sum_type,t3,DGraph.tail,DGraph.head,
    wheel,pulse] at e
  simp only [a,k,ite_and,if_neg h₀,sub_zero,m,sum_ite_irrel,sum_const_zero,
    sum_add_distrib,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true] at e
  rw [sum_sub_distrib]
  unfold DGraph.tail DGraph.head flag
  linear_combination e

theorem around (h : bd (wheel D P) p = 0) (i : Fin 5) :
    p (i,.inr 0) + rim p i - rim p (i-1) = 0 := by
  simpa [flag,rim,add_assoc] using balance h i (fun _ => true)

theorem adjacent (p : Fin 5 → T) (h : ∀ i, p i ≠ p (i-1)) :
    ∃ i, p i ≠ 0 ∧ p (i-1) ≠ 0 := by
  by_contra! a
  have d (i : Fin 5) : p i = 0 ↔ p (i-1) ≠ 0 :=
    ⟨fun e t => h i (e.trans t.symm),fun t => by_contradiction fun w => t (a i w)⟩
  have s : p 0 = 0 ↔ p 4 ≠ 0 := d 0
  have t : p 4 = 0 ↔ p 3 ≠ 0 := d 4
  have u : p 3 = 0 ↔ p 2 ≠ 0 := d 3
  have v : p 2 = 0 ↔ p 1 ≠ 0 := d 2
  have w : p 1 = 0 ↔ p 0 ≠ 0 := d 1
  tauto

set_option synthInstance.maxSize 512 in
theorem signs (m a b c d : T) (hm : m ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (e : m + (a+b) - (c+d) = 0)
    (u : a+b ≠ 0) (v : c+d ≠ 0) :
    a = -m ∧ b = -m ∧ c = m ∧ d = m := by
  have u' : ∀ x y : T, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → x = y := by decide
  have v' : ∀ x y z : T, x ≠ 0 → y ≠ 0 → z ≠ 0 → x + (y+y) - (z+z) = 0 →
      y = -x ∧ z = x := by decide
  obtain rfl := u' _ _ ha hb u
  obtain rfl := u' _ _ hc hd v
  obtain ⟨r,s⟩ := v' _ _ _ hm ha hc e
  exact ⟨r,r,s,s⟩

def Ports.aim (P : Ports V) (v : V) : T :=
  ↑(bit {v} P.m) - ↑(bit {v} P.a) - ↑(bit {v} P.b) - ↑(bit {v} P.c) - ↑(bit {v} P.d)

theorem extract (h : bd (wheel D P) p = 0) (n : ∀ i, p i ≠ 0) :
    ∃ r : E → T, (∀ i, r i ≠ 0) ∧ bd D r = P.aim := by
  obtain ⟨i,a,b⟩ := adjacent (rim p) (by
    intro i e
    have w := around h i
    rw [e,add_sub_cancel_right] at w
    exact n _ w)
  obtain ⟨u,v,y,z⟩ := signs _ _ _ _ _ (n _) (n _) (n _) (n _) (n _) (around h i) a b
  let r (e : E) := p (i,.inl e)
  have w (x : V) : bd D r x + p (i,.inr 0) * P.aim x = 0 := by
    have d := balance h i (fun v => decide (v = x))
    rw [u,v,y,z] at d
    have φ (t : V) (m : T) : flag (fun v => decide (v = x)) t m = m * ↑(bit {x} t) := by
      by_cases j : t = x <;> simp [flag,bit,j]
    have l : (∑ e, (flag (fun v => decide (v = x)) (D.tail e) (p (i,.inl e)) -
        flag (fun v => decide (v = x)) (D.head e) (p (i,.inl e)))) = bd D r x := by
      simp [bd,pulse,r,flag]
    rw [l,φ,φ,φ,φ,φ] at d
    unfold Ports.aim
    linear_combination d
  rcases (by decide : ∀ t : T, t ≠ 0 → t = -1 ∨ t = 1) _ (n (i,.inr 0)) with l|l
  · refine ⟨r,fun e => n _,funext fun x => ?_⟩
    simpa [l,← sub_eq_add_neg,sub_eq_zero] using w x
  refine ⟨-r,fun e => neg_ne_zero.mpr (n _),?_⟩
  rw [bd_neg]
  ext x
  simp only [Pi.neg_apply]
  have j := w x
  rw [l,one_mul] at j
  exact neg_eq_iff_add_eq_zero.mpr j

theorem extension (c : Full 5) (h : Thick D P) :
    ∃ r : E → T, (∀ i, r i ≠ 0) ∧ bd D r = P.aim := by
  obtain ⟨p,z,n⟩ := c _ (wheel_five h)
  exact extract z n

end Kochol

end
end Xu
