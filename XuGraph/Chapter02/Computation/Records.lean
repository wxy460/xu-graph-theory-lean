import XuGraph.Chapter02.Computation.Local
import Mathlib.Data.Nat.Pairing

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

theorem Num.pair (h : Num Γ u) (l : Num Γ v) :
    Num Γ (fun x => Nat.pair (u x) (v x)) :=
  (h.lt l).choose ((l.mul l).add h) (((h.mul h).add h).add l)

def past (w : Valuation) : Valuation := fun j => w (2*j)

def joinBits (w z : Valuation) : Valuation :=
  fun j => if j%2 = 0 then w (j/2) else z (j/2)

@[simp] theorem past_join (w z : Valuation) : past (joinBits w z) = w := by
  funext i
  simp [past,joinBits]

@[simp] theorem odd_join (w z : Valuation) (i : ℕ) : joinBits w z (2*i+1) = z i := by
  rw [joinBits,if_neg (by omega),show (2*i+1)/2 = i by omega]

theorem Clauses.past (h : Clauses Γ F) :
    Clauses Γ (fun x w => F x (Stack.past w)) := by
  obtain ⟨p,q,L,a,e⟩ := h
  refine ⟨p,2*q,fun x i j b => j%2 = 0 ∧ L x i (j/2) b,?_,fun x w => ?_⟩
  · intro B Δ r l z i j hi hj b
    exact ((hj.mod (.const 2)).equal (.const 0)).and (a l z hi (hj.div (.const 2)) b)
  simp only [e,eval_mul,eval_ofNat,Satisfied]
  constructor
  · intro k i hi
    obtain ⟨j,hj,d⟩ := k i hi
    exact ⟨2*j,by omega,by omega,by rw [show 2*j/2 = j by omega];exact d⟩
  intro k i hi
  obtain ⟨j,hj,d,t⟩ := k i hi
  exact ⟨j/2,by omega,by rw [Stack.past,show 2*(j/2) = j by omega];exact t⟩

theorem Local.past (h : Local Γ F) : Local Γ (fun x w => F x (Stack.past w)) :=
  ⟨h.1.past,h.2.past⟩

theorem Obs.past (h : Obs Γ f₀) : Obs Γ (fun x w => f₀ x (Stack.past w)) :=
  fun a => (h a).past

def hot (a : α) (b : α) : Bool := bit (a = b)

theorem hot_inj : Injective (hot (α := α)) := by
  intro a b e
  exact (bit_true.mp (show hot b a = true from e ▸ (show hot a a = true from bit_true.mpr rfl))).symm

variable [Fintype α] [Nonempty α]

def readRecord (α : Type) [Fintype α] [Nonempty α] (w : Valuation) (i : ℕ) : α :=
  invFun hot (fun a => w (2 * Nat.pair i ((Fintype.equivFin α) a).val + 1))

def writeRecords (r : ℕ → α) : Valuation := fun i =>
  let (a,b) := Nat.unpair i
  if h : b < Fintype.card α then hot (r a) ((Fintype.equivFin α).symm ⟨b,h⟩) else false

@[simp] theorem read_written (w : Valuation) (r : ℕ → α) (i : ℕ) :
    readRecord α (joinBits w (writeRecords r)) i = r i := by
  unfold readRecord
  have e : (fun a : α => joinBits w (writeRecords r)
      (2 * Nat.pair i ((Fintype.equivFin α) a).val + 1)) = hot (r i) := by
    funext a
    simp [writeRecords]
  rw [e]
  exact leftInverse_invFun hot_inj _

theorem Num.record (h : Num Γ u) (α : Type) [Fintype α] [Nonempty α] :
    Obs Γ (fun x w => readRecord α w (u x)) := by
  have a : Obs Γ (fun x w a => w (2 * Nat.pair (u x) ((Fintype.equivFin α) a).val + 1)) := by
    apply Obs.forall
    intro b
    exact ((Num.const 2).mul (h.pair (.const _))).succ.probe
  exact a.map (invFun hot)


end

end Xu.Complexity.Stack
