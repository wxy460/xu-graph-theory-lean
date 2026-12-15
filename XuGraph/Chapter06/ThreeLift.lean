import XuGraph.Chapter06.ThreeParallel

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

def Exceptional (P : Task V) (x : V) :=
  P.want x = 0 ∧ ∀ ⦃B⦄, P.Short B → B = {x}

theorem Valid.special (h : P.Valid) (m : x ∈ P.nodes) (r : P.want x = 0) :
    ∃ y ∈ P.nodes, P.Exceptional y := by
  by_cases e : ∃ A, P.Short A
  · obtain ⟨A,a⟩ := e
    obtain ⟨y,rfl,i⟩ := h.exempt a
    exact ⟨y,singleton_subset_iff.mp a.1.1,i,fun _ b => h.unique b a⟩
  exact ⟨x,m,r,fun _ b => False.elim (e ⟨_,b⟩)⟩

theorem Counter.lift (h : P.Counter) (t : P.Exceptional x)
    (s : Q.nodes = P.nodes) (f : Within Q.edges Q.nodes) (g : Q.want = P.want)
    (v : Q.off P.nodes = P.off P.nodes) (n : Q.total P.nodes = P.total P.nodes)
    (u : ∀ A, Q.degree A = P.degree A ∨ Q.degree A + 2 = P.degree A)
    (o : ∀ y, y ≠ x → Q.degree {y} = P.degree {y})
    (l : Q.weight < P.weight) : Q.Solvable := by
  have r (A) : Q.goal A = P.goal A := by simp only [goal,g]
  have k : ∀ ⦃A⦄, Q.Short A → A = {x} := by
    intro A j
    have b : Piece P.nodes A := s ▸ j.1
    by_cases z : 1 < #A
    · have a := h.slack b z
      apply False.elim
      apply j.2
      rw [Adequate,r]
      unfold Slack at a
      rcases u A with e|e <;> omega
    obtain ⟨y,rfl⟩ := (card_eq_one (s := A)).mp (by have := card_pos.mpr b.2.1; omega)
    by_cases i : y = x
    · rw [i]
    apply t.2
    exact ⟨b,fun w => j.2 (by rw [Adequate,r,o y i];exact w)⟩
  apply h.less _ _ l
  refine ⟨f,by rw [s,r,v,h.balance],by rw [s,r,n];exact h.top,?_,?_,
    fun _ _ a b => (k a).trans (k b).symm⟩
  · intro A i
    rw [r,← h.parity A (s ▸ i)]
    rcases u A with e|e <;> omega
  exact fun _ w => ⟨x,k w,g ▸ t.1⟩

theorem Counter.two_neighbors (h : P.Counter) (r : P.Exceptional x)
    (a : s(x,y) ∈ P.edges) (b : s(x,z) ∈ P.edges) : y = z := by
  by_contra! i
  obtain ⟨M,m⟩ := Multiset.exists_cons_of_mem a
  have j : s(x,z) ≠ s(x,y) := by simp only [Ne,Sym2.eq_iff];grind
  obtain ⟨L,d⟩ := Multiset.exists_cons_of_mem ((Multiset.mem_cons.mp (m ▸ b)).resolve_left j)
  rw [d] at m
  let Q := { P with edges := s(y,z) ::ₘ L }
  have f : Within Q.edges Q.nodes :=
    ((show Within (s(x,y) ::ₘ s(x,z) ::ₘ L) P.nodes from m ▸ h.ends).rest.rest).add
      (h.ends a).2 (h.ends b).2
  have u (A : Finset V) : Q.degree A = P.degree A ∨ Q.degree A + 2 = P.degree A := by
    by_cases p : x ∈ A <;> by_cases q : y ∈ A <;> by_cases t : z ∈ A <;>
      simp [degree,Q,total,m,p,q,t] <;> omega
  have o (v : V) (g : v ≠ x) : Q.degree {v} = P.degree {v} := by
    by_cases p : y = v <;> by_cases q : z = v
    · exact (i (p.trans q.symm)).elim
    all_goals simp [degree,Q,total,m,g.symm,p,q]
  have l : Q.weight < P.weight := by simp [Q,weight,m]
  obtain ⟨D,a',c⟩ := h.lift (Q := Q) r rfl f rfl rfl rfl u o l
  obtain ⟨H,t,p⟩ := peel (L := L) (x := y) (y := z) a'
  apply h.bad
  rcases p with rfl|rfl
  · refine ⟨(y,x) ::ₘ (x,z) ::ₘ H,by rw [forget_cons,forget_cons,t,m,Sym2.eq_swap (a := y) (b := x)],?_⟩
    intro v g
    have k : net ((y,z) ::ₘ H) {v} + P.off {v} = P.want v := c v g
    rw [← k,net_cons,net_cons,net_cons]
    abel
  refine ⟨(z,x) ::ₘ (x,y) ::ₘ H,?_,?_⟩
  · rw [forget_cons,forget_cons,t,m,Multiset.cons_swap,Sym2.eq_swap (a := z) (b := x)]
  intro v g
  have k : net ((z,y) ::ₘ H) {v} + P.off {v} = P.want v := c v g
  rw [← k,net_cons,net_cons,net_cons]
  abel

end Task

end ModThree

end
end Xu
