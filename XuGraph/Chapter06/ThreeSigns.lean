import XuGraph.Chapter06.ThreeLift

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

def rev (P : Task V) : Task V := ⟨P.nodes,P.edges,P.minus,P.plus,fun x => -P.want x⟩

@[simp] theorem rev_total (P : Task V) (A : Finset V) : P.rev.total A = P.total A := by
  simp [rev,total,add_comm]

@[simp] theorem rev_off (P : Task V) (A : Finset V) : P.rev.off A = -P.off A := by
  simp [rev,off,sum_sub_distrib]

@[simp] theorem rev_goal (P : Task V) (A : Finset V) : P.rev.goal A = -P.goal A := by
  simp [rev,goal]

@[simp] theorem rev_degree (P : Task V) (A : Finset V) : P.rev.degree A = P.degree A := by
  rw [degree,rev_total];rfl

@[simp] theorem rev_short (P : Task V) (A : Finset V) : P.rev.Short A ↔ P.Short A := by
  simp only [Short,Adequate,rev_degree,rev_goal,gap_neg];rfl

theorem Counter.rev (h : P.Counter) : P.rev.Counter := by
  apply h.same (Q := P.rev) _ rfl
  · rintro ⟨D,f,t⟩
    refine ⟨oppose D,by rw [forget_oppose,f];rfl,fun x m => ?_⟩
    have e := t x m
    rw [rev_off,show P.rev.want x = -P.want x from rfl] at e
    rw [net_oppose,← neg_inj,neg_add,neg_neg]
    exact e
  constructor
  · exact h.ends
  · rw [rev_goal,rev_off]
    exact congrArg Neg.neg h.balance
  · rw [rev_goal,rev_total,gap_neg]
    exact h.top
  · intro A a
    rw [rev_degree,rev_goal,gap_neg]
    exact h.parity A a
  · intro A a
    obtain ⟨x,j,l⟩ := h.exempt ((rev_short _ _).mp a)
    exact ⟨x,j,by simp [Task.rev,l]⟩
  exact fun _ _ a b => h.unique ((rev_short _ _).mp a) ((rev_short _ _).mp b)

theorem Smallest.rev (h : P.Smallest) : P.rev.Smallest :=
  ⟨h.toCounter.rev,fun Q t => by rw [rev_total];exact h.few Q t⟩

theorem Exceptional.rev (h : P.Exceptional x) : P.rev.Exceptional x :=
  ⟨by simp [Task.rev,h.1],fun _ a => h.2 ((rev_short _ _).mp a)⟩

def up (p : V → ℕ) (x v : V) := p v + if x = v then 1 else 0
def down (p : V → ℕ) (x v : V) := p v - if x = v then 1 else 0

theorem sum_up (p : V → ℕ) (x : V) (A : Finset V) :
    ∑ v ∈ A, up p x v = (∑ v ∈ A, p v) + bit A x := by
  simp only [up,sum_add_distrib,sum_bit]

theorem sum_down {p : V → ℕ} (a : 0 < p x) (A : Finset V) :
    (∑ v ∈ A, down p x v) + bit A x = ∑ v ∈ A, p v := by
  rw [← sum_bit,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases b : x = y
  · subst y
    simp only [down,if_true]
    omega
  simp [down,b]

theorem cast_down {p : V → ℕ} (a : 0 < p x) (A : Finset V) :
    ((∑ v ∈ A, down p x v : ℕ) : R) = ((∑ v ∈ A, p v : ℕ) : R) - bit A x := by
  rw [eq_sub_iff_add_eq,← Nat.cast_add,sum_down a]

theorem off_sums (P : Task V) (A : Finset V) :
    P.off A = ((∑ v ∈ A, P.plus v : ℕ) : R) - ↑(∑ v ∈ A, P.minus v : ℕ) := by
  simp [off,sum_sub_distrib]

theorem total_sums (P : Task V) (A : Finset V) :
    P.total A = (∑ v ∈ A, P.plus v) + ∑ v ∈ A, P.minus v :=
  sum_add_distrib

end Task

end ModThree

end
end Xu
