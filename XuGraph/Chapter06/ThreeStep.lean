import XuGraph.Chapter06.ThreeZero

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

def Safe (P Q : Task V) (A : Finset V) :=
  Q.degree A % 2 = gap (Q.goal A) % 2 ∧ (Piece P.nodes A → Q.Adequate A)

theorem safe_change (n : Q.nodes = P.nodes) (e : Within Q.edges Q.nodes)
    (b : Q.goal P.nodes = Q.off P.nodes)
    (t : Q.total P.nodes ≤ 4 + gap (Q.goal P.nodes))
    (h : ∀ A ⊆ P.nodes, Safe P Q A) : Q.Valid := by
  apply plain e (by rwa [n]) (by rwa [n])
  · exact fun A a => (h A (n ▸ a)).1
  intro A a
  rw [n] at a
  exact (h A a.1).2 a

theorem Counter.fixed (h : P.Counter) (a : A ⊆ P.nodes)
    (e : Q.goal A = P.goal A) (d : Q.degree A = P.degree A) : Safe P Q A := by
  simp only [Safe,Adequate,d,e]
  exact ⟨h.parity _ a,fun w => h.enough w⟩

theorem Counter.step (h : P.Counter) (a : A ⊆ P.nodes) (i : x ∈ A)
    (d : Q.degree A + 1 = P.degree A)
    (e : gap (Q.goal A) % 2 = (gap (P.goal A)+1) % 2)
    (g : gap (Q.goal A) ≤ gap (P.goal A) + 1)
    (o : A = {x} → gap (Q.goal A) + 1 = gap (P.goal A)) : Safe P Q A := by
  have v := h.parity _ a
  refine ⟨by omega,fun w => ?_⟩
  unfold Adequate
  by_cases k : 1 < #A
  · have l := h.slack w k
    unfold Slack at l
    omega
  have j := o (eq_of_subset_of_card_le (singleton_subset_iff.mpr i) (by rw [card_singleton];omega)).symm
  have l := h.enough w
  unfold Adequate at l
  omega

theorem Counter.drop (h : P.Counter) (a : A ⊆ P.nodes) (i : x ∈ A)
    (d : Q.degree A + 1 = P.degree A) (e : Q.goal A = P.goal A - 1)
    (p : Rising (P.want x) ∨ P.want x = 3) : Safe P Q A := by
  apply h.step a i d (e.symm ▸ gap_pred _) (e.symm ▸ (gap_step _).2)
  intro j
  rw [e,j,goal_one]
  exact gap_lower _ p

theorem Counter.gain (h : P.Counter) (a : A ⊆ P.nodes) (i : x ∈ A)
    (d : Q.degree A + 1 = P.degree A) (e : Q.goal A = P.goal A + 1)
    (p : Rising (-P.want x) ∨ P.want x = 3) : Safe P Q A := by
  apply h.step a i d (e.symm ▸ gap_succ _) (e.symm ▸ (gap_step _).1)
  intro j
  rw [e,j,goal_one]
  exact gap_raise _ p

def atOne (x v : V) : R := if x = v then 1 else 0

theorem sum_atOne (x : V) (A : Finset V) : ∑ v ∈ A, atOne x v = bit A x := by
  simp [atOne,bit]

@[simp] theorem atOne_single (x v : V) : atOne x v = ↑(bit {v} x) := by
  simpa using sum_atOne x {v}

theorem Counter.opposite (h : P.Counter) (w : s(x,y) ∈ P.edges)
    (p : Rising (P.want x) ∨ P.want x = 3)
    (r : Rising (-P.want y) ∨ P.want y = 3) : False := by
  obtain ⟨i,j⟩ := h.ends w
  obtain ⟨L,l⟩ := Multiset.exists_cons_of_mem w
  let Q := { P with edges := L, want := fun v => P.want v - atOne x v + atOne y v }
  have u (A : Finset V) : Q.goal A = P.goal A - bit A x + bit A y := by
    simp only [goal,Q,sum_add_distrib,sum_sub_distrib,sum_atOne]
  have o : Q.goal P.nodes = P.goal P.nodes := by simp [u,i,j]
  have v : Q.Valid := by
    refine safe_change (P := P) rfl (show Within (s(x,y) ::ₘ L) P.nodes from l ▸ h.ends).rest
      (o.trans h.balance) (by rw [o];exact h.top) ?_
    intro A a
    have k : P.degree A = crosses A s(x,y) + Q.degree A := by
      rw [degree,l,width_cons,add_assoc];rfl
    by_cases b : x ∈ A <;> by_cases c : y ∈ A
    · exact h.fixed a (by simp [u,b,c]) (by simpa [b,c] using k.symm)
    · exact h.drop a b (by simpa [b,c,add_comm] using k.symm) (by simp [u,b,c]) p
    · exact h.gain a c (by simpa [b,c,add_comm] using k.symm) (by simp [u,b,c]) r
    exact h.fixed a (by simp [u,b,c]) (by simpa [b,c] using k.symm)
  obtain ⟨D,f,c⟩ := h.less _ v (by simp [weight,Q,l])
  apply h.bad
  refine ⟨(x,y) ::ₘ D,by rw [forget_cons,f,l],?_⟩
  intro z m
  have b : net D {z} + P.off {z} = P.want z - atOne x z + atOne y z := c z m
  rw [atOne_single,atOne_single] at b
  rw [net_cons,add_assoc,b]
  abel

theorem Counter.strict (h : P.Counter) (m : x ∈ P.nodes) :
    Rising (P.want x) ∨ Rising (-P.want x) := by
  rcases signs _ (h.nonzero m) with b|b|b
  · exact Or.inl b
  · exact Or.inr b
  obtain ⟨y,j,_,e⟩ := h.neighbor m
  rcases signs _ (h.nonzero j) with a|a
  · exact (h.opposite (Sym2.eq_swap ▸ e : s(y,x) ∈ P.edges) (Or.inl a) (Or.inr b)).elim
  exact (h.opposite e (Or.inr b) a).elim

def Positive (P : Task V) := ∀ x ∈ P.nodes, Rising (P.want x)

theorem Counter.common (h : P.Counter) : P.Positive ∨ P.rev.Positive := by
  by_cases j : ∃ x ∈ P.nodes, Rising (P.want x)
  · left
    obtain ⟨x,m,p⟩ := j
    intro y r
    by_contra b
    let A := P.nodes.filter (fun x => Rising (P.want x))
    have a : Piece P.nodes A := ⟨filter_subset _ _,⟨x,mem_filter.mpr ⟨m,p⟩⟩,
      fun l => b (mem_filter.mp (l r)).2⟩
    obtain ⟨u,c,v,d,e⟩ := width_pos.mp (h.connected a)
    have s := (h.ends e).2
    have t := (h.strict s).resolve_left (fun w => d (mem_filter.mpr ⟨s,w⟩))
    exact h.opposite e (Or.inl (mem_filter.mp c).2) (Or.inl t)
  exact Or.inr (fun x m => (h.strict m).resolve_left (fun v => j ⟨x,m,v⟩))

end Task

end ModThree

end
end Xu
