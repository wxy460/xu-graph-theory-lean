import XuGraph.Chapter06.ThreePiece

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

theorem Counter.no_loop (h : P.Counter) (x : V) : s(x,x) ∉ P.edges := by
  intro m
  obtain ⟨L,e⟩ := Multiset.exists_cons_of_mem m
  let Q := { P with edges := L }
  have d (A : Finset V) : P.degree A = Q.degree A := by simp [degree,total,Q,e]
  have f : ∀ ⦃A⦄, Q.Short A → P.Short A := by
    intro A t
    exact ⟨t.1,fun w => t.2 (show 4 + gap (P.goal A) ≤ Q.degree A from (d A) ▸ (show 4 + gap (P.goal A) ≤ P.degree A from w))⟩
  have g : Q.Valid := by
    refine ⟨(show Within (s(x,x) ::ₘ L) P.nodes from e ▸ h.ends).rest,h.balance,h.top,?_,
      fun _ r => h.exempt (f r),fun _ _ r t => h.unique (f r) (f t)⟩
    intro A t
    rw [← d]
    exact h.parity A t
  have lt : Q.weight < P.weight := by simp [weight,Q,e]
  obtain ⟨D,b,i⟩ := h.less _ g lt
  apply h.bad
  exact ⟨(x,x) ::ₘ D,by rw [forget_cons,e,b],fun v a => by simp only [net_cons,sub_self,zero_add];exact i v a⟩

theorem Counter.naked (h : P.Counter) (m : x ∈ P.nodes) (r : P.want x = 0)
    (t : P.total {x} = 0) (w : width P.edges {x} = 0) : False := by
  obtain ⟨y,a,b⟩ : ∃ y ∈ P.nodes, y ≠ x := by
    by_contra! e
    exact (piece_one x m h.many).2.2 (fun v k => mem_singleton.mpr (e v k))
  have free (z : V) : s(x,z) ∉ P.edges := by
    intro k
    by_cases i : z = x
    · subst z
      exact h.no_loop x k
    exact (width_pos.mpr ⟨x,mem_singleton_self _,z,by simpa using i,k⟩).ne' w
  obtain ⟨D,f,_,p⟩ := h.shrink (A := {x,y}) (insert_subset m (singleton_subset_iff.mpr a)) (by rw [card_pair b.symm];decide)
  have u : Within (forget D) (P.nodes.erase x) := by
    rw [f]
    intro v z k
    have l : v ≠ x := by rintro rfl; exact free z k
    have j : z ≠ x := by rintro rfl; exact free v (Sym2.eq_swap ▸ k)
    exact ⟨mem_erase.mpr ⟨l,(h.ends k).1⟩,mem_erase.mpr ⟨j,(h.ends k).2⟩⟩
  apply h.bad
  apply h.last f a
  intro v g i
  by_cases d : v = x
  · subst v
    simp only [total_one] at t
    simp [net_outside u (notMem_erase _ _),r,(Nat.add_eq_zero_iff.mp t).1,(Nat.add_eq_zero_iff.mp t).2]
  exact p v g (by simp [i,d])

theorem Counter.short_pos (h : P.Counter) (v : P.Short A) : 0 < width P.edges A := by
  obtain ⟨x,rfl,r⟩ := h.exempt v
  have m := singleton_subset_iff.mp v.1.1
  have c := v.1.compl
  have g : P.Adequate (P.nodes \ {x}) := by
    by_contra t
    have a := h.unique v ⟨c,t⟩
    exact (mem_sdiff.mp (a ▸ mem_singleton_self x : x ∈ P.nodes \ {x})).2 (mem_singleton_self _)
  have k : P.goal (P.nodes \ {x}) = P.goal P.nodes := by
    rw [goal,sum_sdiff_eq_sub v.1.1,sum_singleton,r,sub_zero]
    rfl
  have j : P.total (P.nodes \ {x}) + P.total {x} = P.total P.nodes := sum_sdiff v.1.1
  by_contra! t
  have w := Nat.eq_zero_of_le_zero t
  rw [Adequate,degree,width_compl h.ends,w,k] at g
  have := h.top
  exact h.naked m r (by omega) w

theorem Counter.connected (h : P.Counter) (v : Piece P.nodes A) : 0 < width P.edges A := by
  by_cases a : P.Adequate A
  · by_cases b : P.Adequate (P.nodes \ A)
    · have j : P.total (P.nodes \ A) + P.total A = P.total P.nodes := sum_sdiff v.1
      rw [Adequate,degree,width_compl h.ends] at b
      rw [Adequate,degree] at a
      have := h.seven
      omega
    rw [← width_compl h.ends]
    exact h.short_pos ⟨v.compl,b⟩
  exact h.short_pos ⟨v,a⟩

theorem Counter.neighbor (h : P.Counter) (m : x ∈ P.nodes) :
    ∃ y ∈ P.nodes, x ≠ y ∧ s(x,y) ∈ P.edges := by
  obtain ⟨u,b,y,i,t⟩ := width_pos.mp (h.connected (piece_one x m h.many))
  obtain rfl := mem_singleton.mp b
  exact ⟨y,(h.ends t).2,Ne.symm (mt mem_singleton.mpr i),t⟩

end Task

end ModThree

end
end Xu
