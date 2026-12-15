import XuGraph.Chapter06.ThreeRoot

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

theorem gap_three (r : R) : gap (r+3) % 2 = (gap r+1)%2 := by revert r;decide

theorem Smallest.impossible (h : P.Smallest) (p : P.Positive) : False := by
  obtain ⟨x,m,g⟩ := h.incoming p
  let Q := { P with plus := up (up P.plus x) x, minus := down P.minus x, want := fun v => P.want v + atOne x v + atOne x v + atOne x v }
  have r (A : Finset V) : Q.off A = P.off A + bit A x + bit A x + bit A x := by
    simp only [Q,off_sums,sum_up,Nat.cast_add,cast_down g]
    abel
  have u (A : Finset V) : Q.goal A = P.goal A + bit A x + bit A x + bit A x := by
    simp only [goal,Q,sum_add_distrib,sum_atOne]
  have j (A : Finset V) : Q.total A = P.total A + bit A x := by
    simp only [Q,total_sums,sum_up]
    have := sum_down g A
    omega
  have i (A : Finset V) (a : x ∈ A) : Q.goal A = P.goal A + 3 := by
    rw [u,bit_in a,Nat.cast_one,add_assoc,add_assoc,show (1 : R) + (1+1) = 3 by decide]
  have v : Q.Valid := by
    refine safe_change (P := P) rfl h.ends (by rw [r,u,h.balance]) ?_ ?_
    · obtain ⟨b,c⟩ := h.bound p
      rw [j,bit_in m,i _ m,b]
      exact adjusted _ c
    intro A a
    have k : Q.degree A = P.degree A + bit A x := by rw [degree,j,← add_assoc];rfl
    by_cases b : x ∈ A
    · have e := i _ b
      rw [bit_in b] at k
      have t := h.parity _ a
      refine ⟨by rw [k,e,gap_three];omega,fun s => ?_⟩
      rw [Adequate,k,e,gap_switch]
      by_cases f : 1 < #A
      · have d := h.slack s f
        unfold Slack at d
        omega
      have o : A = {x} :=
        (eq_of_subset_of_card_le (singleton_subset_iff.mpr b) (by rw [card_singleton];omega)).symm
      have w := h.enough s
      have z : 0 < gap (P.goal A) := by rw [o,goal_one];exact gap_pos (h.nonzero m)
      unfold Adequate at w
      omega
    exact h.fixed a (by simp [u,b]) (by simp [k,b])
  have c : Q.Counter := by
    apply h.same v rfl
    rintro ⟨D,f,a⟩
    refine ⟨D,f,fun z l => ?_⟩
    have e := a z l
    rw [r,← goal_one Q z,u,goal_one,← add_assoc,← add_assoc,← add_assoc] at e
    exact add_right_cancel (add_right_cancel (add_right_cancel e))
  rcases c.common with b|b
  · have z := b x m
    have e := i {x} (mem_singleton_self x)
    rw [goal_one,goal_one] at e
    exact (switch_sign (p x m)).2 (e ▸ z)
  have o := piece_one x m h.many
  obtain ⟨y,w,t⟩ := not_subset.mp o.2.2
  have z : Rising (-Q.want y) := b y w
  have l : Q.want y = P.want y := by rw [← goal_one,u];simp [bit,show x ≠ y by simpa [eq_comm] using t]
  exact (rising_ne (p y w)).2.2 (l ▸ z)

theorem Valid.orient (h : P.Valid) : P.Solvable := by
  by_contra e
  obtain ⟨Q,k⟩ := minimal h e
  rcases k.common with p|p
  · exact k.impossible p
  exact k.rev.impossible p

end Task

end ModThree

end
end Xu
