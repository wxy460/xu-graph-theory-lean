import XuGraph.Chapter06.FlowCuts

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace DGraph.Six

variable {V E A : Type*} {D : DGraph V E} {I J K : Finset E} {U S T : Set V}
  {x y z u v : V} {i j : E}
variable [AddCommGroup A] [DecidableEq V]
  {p q : E → A} {t r : V → A} {b : A}

def pulse (x y : V) (b : A) (v : V) :=
  (if x = v then b else 0) - (if y = v then b else 0)

def atom [DecidableEq E] (i : E) (b : A) (j : E) := if j = i then b else 0

def Live (I : Finset E) (p : E → A) := ∀ ⦃i⦄, i ∉ I → p i = 0

def mass [Fintype V] (t : V → A) (S : Set V) := ∑ v, if v ∈ S then t v else 0

def bd [Fintype E] (D : DGraph V E) (p : E → A) (v : V) :=
  ∑ i, pulse (D.tail i) (D.head i) (p i) v

@[simp] theorem atom_self [DecidableEq E] : atom i b i = b := by simp [atom]
theorem atom_ne [DecidableEq E] (h : j ≠ i) : atom i b j = 0 := if_neg h

@[simp] theorem pulse_zero : pulse x y (0 : A) = 0 := by ext; simp [pulse]
@[simp] theorem pulse_loop : pulse x x b = 0 := by ext; simp [pulse]
theorem pulse_tail (n : x ≠ y) : pulse x y b x = b := by simp [pulse,n.symm]
theorem pulse_head (n : x ≠ y) : pulse x y b y = -b := by simp [pulse,n]
theorem pulse_other (l : x ≠ z) (r : y ≠ z) : pulse x y b z = 0 := by simp [pulse,l,r]

theorem Live.mono (h : Live I p) (l : I ⊆ J) : Live J p :=
  fun _ n => h (mt (@l _) n)

theorem Live.add (h : Live I p) (k : Live I q) : Live I (p+q) :=
  fun i n => by simp [h n,k n]

theorem Live.neg (h : Live I p) : Live I (-p) :=
  fun i n => by simp [h n]

theorem Live.sub (h : Live I p) (k : Live I q) : Live I (p-q) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem live_atom [DecidableEq E] (m : i ∈ I) : Live I (atom i b) :=
  fun _ n => atom_ne (fun e => n (e.symm ▸ m))

theorem live_zero : Live I (0 : E → A) := fun _ _ => rfl

section
variable [Fintype V]

private theorem ite_sub_zero {P : Prop} [Decidable P] (a b : A) :
    (if P then a-b else 0) = (if P then a else 0) - (if P then b else 0) := by
  split <;> simp

theorem mass_pulse : mass (pulse x y b) S =
    (if x ∈ S then b else 0) - (if y ∈ S then b else 0) := by
  unfold mass pulse
  simp_rw [ite_sub_zero, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single x] <;> simp_all
    intro v n
    simp [Ne.symm n]
  · rw [sum_eq_single y] <;> simp_all
    intro v n
    simp [Ne.symm n]

omit [DecidableEq V] in
theorem mass_sub : mass (t-r) S = mass t S - mass r S := by
  simp only [mass, Pi.sub_apply,ite_sub_zero,sum_sub_distrib]

omit [DecidableEq V] in
theorem mass_eq (h : ∀ v, (if v ∈ S then t v else 0) = if v ∈ T then r v else 0) :
    mass t S = mass r T :=
  sum_congr rfl (fun v _ => h v)

omit [DecidableEq V] in
theorem mass_one (m : x ∈ S) (h : ∀ v ∈ S, v ≠ x → t v = 0) : mass t S = t x := by
  unfold mass
  rw [sum_eq_single x]
  · simp [m]
  · intro v _ n
    split
    · exact h _ ‹_› n
    rfl
  simp

end

variable [Fintype E]

@[simp] theorem bd_zero : bd D (0 : E → A) = 0 := by
  ext; simp [bd,pulse]

theorem bd_add : bd D (p+q) = bd D p + bd D q := by
  ext v
  simp only [bd,Pi.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold pulse
  split_ifs <;> abel

theorem bd_neg : bd D (-p) = -bd D p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bd_add,neg_add_cancel,bd_zero]

theorem bd_sub : bd D (p-q) = bd D p - bd D q := by
  rw [sub_eq_add_neg,bd_add,bd_neg,sub_eq_add_neg]

theorem bd_atom [DecidableEq E] : bd D (atom i b) = pulse (D.tail i) (D.head i) b := by
  ext v
  unfold bd
  rw [sum_eq_single i]
  · rw [atom_self]
  · intro j _ n
    rw [atom_ne n,pulse_zero]
    rfl
  simp

theorem mass_bd [Fintype V] (l : Live I p) (h : Closed D I S) : mass (bd D p) S = 0 := by
  unfold mass bd
  have aux (v : V) (f : E → A) : (if v ∈ S then ∑ i, f i else 0) =
      ∑ i, if v ∈ S then f i else 0 := by split <;> simp_all
  simp_rw [aux]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  change mass (pulse (D.tail i) (D.head i) (p i)) S = 0
  rw [mass_pulse]
  by_cases m : i ∈ I
  · simp [h i m]
  simp [l m]

end DGraph.Six

end
end Xu
