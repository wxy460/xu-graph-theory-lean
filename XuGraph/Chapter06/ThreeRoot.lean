import XuGraph.Chapter06.ThreeStep

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

theorem Smallest.no_plus (h : P.Smallest) (p : P.Positive) (m : x ∈ P.nodes) :
    P.plus x = 0 := by
  by_contra! e
  have g := Nat.pos_of_ne_zero e
  let Q := { P with plus := down P.plus x, want := fun v => P.want v - atOne x v }
  have r (A : Finset V) : Q.off A = P.off A - bit A x := by
    simp only [Q,off_sums,cast_down g]
    abel
  have u (A : Finset V) : Q.goal A = P.goal A - bit A x := by
    simp only [goal,Q,sum_sub_distrib,sum_atOne]
  have j (A : Finset V) : Q.total A + bit A x = P.total A := by
    simp only [Q,total_sums]
    have := sum_down g A
    omega
  have l := j P.nodes
  rw [bit_in m] at l
  have v : Q.Valid := by
    refine safe_change (P := P) rfl h.ends (by rw [r,u,h.balance]) ?_ ?_
    · have d := (gap_step (P.goal P.nodes-1)).1
      rw [sub_add_cancel] at d
      rw [u,bit_in m,Nat.cast_one]
      have := h.top
      omega
    intro A a
    have k : Q.degree A + bit A x = P.degree A := by rw [degree,add_assoc,j];rfl
    by_cases b : x ∈ A
    · exact h.drop a b (by simpa only [bit_in b] using k) (by simp [u,b]) (Or.inl (p x m))
    exact h.fixed a (by simp [u,b]) (by simpa only [bit_out b,add_zero] using k)
  have t : Q.Counter := by
    apply h.same v rfl
    rintro ⟨D,f,a⟩
    refine ⟨D,f,fun z i => ?_⟩
    have c : net D {z} + Q.off {z} = P.want z - atOne x z := a z i
    rw [r,← add_sub_assoc,atOne_single] at c
    simpa only [sub_left_inj] using c
  have := h.few _ t
  change P.total P.nodes ≤ Q.total P.nodes at this
  omega

theorem Counter.root (h : P.Counter) : 2 < P.total P.nodes := by
  by_contra! b
  obtain ⟨x,m,_,_,_⟩ := one_lt_card.mp h.many
  obtain ⟨z,a,_,e⟩ := h.neighbor m
  obtain ⟨L,l⟩ := Multiset.exists_cons_of_mem e
  let Q := { P with edges := L, plus := up P.plus x, minus := up P.minus z }
  have w (A : Finset V) : Q.total A = P.total A + bit A x + bit A z := by
    simp only [Q,total_sums,sum_up]
    omega
  have r (A : Finset V) : Q.off A = P.off A + bit A x - bit A z := by
    simp only [Q,off_sums,sum_up,Nat.cast_add]
    abel
  have v : Q.Valid := by
    refine safe_change (P := P) rfl (show Within (s(x,z) ::ₘ L) P.nodes from l ▸ h.ends).rest
      (by rw [r,bit_in m,bit_in a,add_sub_cancel_right];exact h.balance) ?_ ?_
    · rw [w,bit_in m,bit_in a]
      omega
    intro A s
    have g : Q.goal A = P.goal A := rfl
    have u : Q.degree A = P.degree A ∨ Q.degree A = P.degree A + 2 := by
      rw [degree,degree,l,width_cons,w,show Q.edges = L from rfl]
      by_cases d : x ∈ A <;> by_cases c : z ∈ A <;> simp [d,c] <;> omega
    rcases u with d|d
    · exact h.fixed s g d
    have t := h.parity A s
    rw [Safe,d,g]
    refine ⟨by omega,fun q => ?_⟩
    rw [Adequate,d,g]
    exact le_trans (h.enough q) (Nat.le_add_right _ _)
  obtain ⟨D,f,k⟩ := h.less _ v (by simp [Q,weight,l])
  apply h.bad
  refine ⟨(x,z) ::ₘ D,by rw [forget_cons,f,l],?_⟩
  intro t g
  have d : net D {t} + Q.off {t} = P.want t := k t g
  rw [← d,r,net_cons]
  abel

theorem Smallest.bound (h : P.Smallest) (p : P.Positive) :
    P.goal P.nodes = -(P.total P.nodes : R) ∧ P.total P.nodes ≤ 5 := by
  have k : ∑ v ∈ P.nodes, P.plus v = 0 := sum_eq_zero (fun _ m => h.no_plus p m)
  have e : P.goal P.nodes = -(P.total P.nodes : R) := by
    rw [h.balance,off_sums,total_sums,k,Nat.cast_zero,zero_sub,zero_add]
  exact ⟨e,crowded _ (by rw [← e];exact h.top)⟩

theorem Smallest.incoming (h : P.Smallest) (p : P.Positive) :
    ∃ x ∈ P.nodes, 0 < P.minus x := by
  by_contra! f
  have k : P.total P.nodes = 0 := sum_eq_zero fun x m => by
    rw [h.no_plus p m,Nat.eq_zero_of_le_zero (f x m),zero_add]
  exact h.root.not_ge (by omega)

end Task

end ModThree

end
end Xu
