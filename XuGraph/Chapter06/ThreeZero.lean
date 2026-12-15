import XuGraph.Chapter06.ThreeSigns

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

theorem Counter.outgoing (h : P.Counter) (m : x ∈ P.nodes) (r : P.Exceptional x) :
    P.plus x = 0 := by
  by_contra! t
  have p := Nat.pos_of_ne_zero t
  obtain ⟨y,j,i,e⟩ := h.neighbor m
  obtain ⟨L,l⟩ := Multiset.exists_cons_of_mem e
  let Q := { P with plus := up (down P.plus x) y, edges := L }
  have v (A : Finset V) : Q.off A = P.off A - bit A x + bit A y := by
    simp only [off_sums,Q,sum_up,Nat.cast_add,cast_down p]
    abel
  have n (A : Finset V) : Q.total A + bit A x = P.total A + bit A y := by
    simp only [total_sums,Q,sum_up]
    have := sum_down p A
    omega
  have u (A : Finset V) : Q.degree A = P.degree A ∨ Q.degree A + 2 = P.degree A := by
    have a := n A
    rw [degree,degree,l,width_cons,crosses_mk,show Q.edges = L from rfl]
    by_cases b : x ∈ A <;> by_cases c : y ∈ A <;> simp [b,c] at a ⊢ <;> omega
  have o (z : V) (g : z ≠ x) : Q.degree {z} = P.degree {z} := by
    have a := n {z}
    rw [degree,degree,l,width_cons,crosses_mk,show Q.edges = L from rfl]
    by_cases b : y = z <;> simp [g.symm,b] at a ⊢ <;> omega
  have w : Q.weight < P.weight := by simp [Q,weight,l]
  have a : Within Q.edges Q.nodes := (show Within (s(x,y) ::ₘ L) P.nodes from l ▸ h.ends).rest
  have b : Q.total P.nodes = P.total P.nodes := by simpa [m,j] using n P.nodes
  have c : Q.off P.nodes = P.off P.nodes := by simp [v,m,j]
  obtain ⟨D,f,k⟩ := h.lift (Q := Q) r rfl a rfl c b u o w
  apply h.bad
  refine ⟨(y,x) ::ₘ D,by rw [forget_cons,f,l,Sym2.eq_swap (a := y) (b := x)],?_⟩
  intro z d
  have q : net D {z} + Q.off {z} = P.want z := k z d
  rw [← q,net_cons,v]
  abel

theorem Counter.nonzero (h : P.Counter) (m : x ∈ P.nodes) : P.want x ≠ 0 := by
  intro i
  obtain ⟨u,a,r⟩ := h.special m i
  obtain ⟨y,_,_,b⟩ := h.neighbor a
  have k : P.minus u = 0 := h.rev.outgoing a r.rev
  exact h.parallel a r.1 (by rw [total_one,k,h.outgoing a r,add_zero]) b
    (fun _ e => h.two_neighbors r e b)

theorem Counter.enough (h : P.Counter) (a : Piece P.nodes A) : P.Adequate A := by
  by_contra j
  obtain ⟨x,rfl,r⟩ := h.exempt ⟨a,j⟩
  exact h.nonzero (singleton_subset_iff.mp a.1) r

theorem Counter.enough_at (h : P.Counter) (m : x ∈ P.nodes) :
    4 + gap (P.want x) ≤ P.degree {x} := by
  simpa [Adequate] using h.enough (piece_one x m h.many)

end Task

end ModThree

end
end Xu
