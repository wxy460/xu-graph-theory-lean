import XuGraph.Chapter06.ThreeCollapse

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

def weight (P : Task V) := #P.nodes + P.edges.card

structure Counter (P : Task V) : Prop extends P.Valid where
  bad : ¬P.Solvable
  less : ∀ Q : Task V, Q.Valid → Q.weight < P.weight → Q.Solvable

structure Smallest (P : Task V) : Prop extends P.Counter where
  few : ∀ Q : Task V, Q.Counter → P.total P.nodes ≤ Q.total Q.nodes

theorem minimal (h : P.Valid) (n : ¬P.Solvable) : ∃ Q : Task V, Q.Smallest := by
  have a : ∃ i, ∃ Q : Task V, Q.Valid ∧ ¬Q.Solvable ∧ Q.weight = i :=
    ⟨_,P,h,n,rfl⟩
  obtain ⟨H,g,b,t⟩ := Nat.find_spec a
  have w : H.Counter := by
    refine ⟨g,b,fun T d e => ?_⟩
    by_contra f
    exact e.not_ge (t.symm ▸ (Nat.find_min' a ⟨T,d,f,rfl⟩ : Nat.find a ≤ T.weight))
  have c : ∃ i, ∃ Q : Task V, Q.Counter ∧ Q.total Q.nodes = i := ⟨_,H,w,rfl⟩
  obtain ⟨T,d,k⟩ := Nat.find_spec c
  exact ⟨T,d,fun W j => k.symm ▸ (Nat.find_min' c ⟨W,j,rfl⟩ : Nat.find c ≤ W.total W.nodes)⟩

theorem Counter.many (h : P.Counter) : 1 < #P.nodes :=
  lt_of_not_ge fun s => h.bad (small h.toValid s)

theorem Counter.same (h : P.Counter) (v : Q.Valid) (s : Q.weight = P.weight)
    (n : Q.Solvable → P.Solvable) : Q.Counter :=
  ⟨v,fun y => h.bad (n y),fun T g e => h.less T g (e.trans_eq s)⟩

theorem Counter.shrink (h : P.Counter) (a : A ⊆ P.nodes) (s : 1 < #A) :
    ∃ D, forget D = P.edges ∧ net D A + P.off A = P.goal A ∧
      ∀ x ∈ P.nodes, x ∉ A → net D {x} + P.off {x} = P.want x := by
  obtain ⟨z,b,y,c,n⟩ := one_lt_card.mp s
  let q := fun x => if x ∈ A then z else x
  have r : #(P.nodes.image q) < #P.nodes := by
    refine lt_of_le_of_ne card_image_le ?_
    intro e
    exact n (card_image_iff.mp e (a b) (a c) (by simp [q,c]))
  have u : (P.collapse q).weight < P.weight := by
    simp only [weight,collapse,Multiset.card_map]
    exact Nat.add_lt_add_right r _
  obtain ⟨D,f,g⟩ := pull_back h.toValid (h.less _ (h.collapse q) u)
  have m : z ∈ (P.collapse q).nodes := mem_image.mpr ⟨z,a b,by simp [q]⟩
  have e : P.pre q {z} = A := by
    ext x
    by_cases v : x ∈ A
    · simp [pre,q,v,a v]
    have p : x ≠ z := fun t => v (t.symm ▸ b)
    simp [pre,q,v,p]
  refine ⟨D,f,by simpa only [e] using g {z} (singleton_subset_iff.mpr m),?_⟩
  intro x j t
  have d : z ≠ x := fun w => t (w ▸ b)
  have l : P.pre q {x} = {x} := by
    ext v
    by_cases i : v ∈ A
    · have p : v ≠ x := fun w => t (w ▸ i)
      simp [pre,q,i,p,d]
    simp only [pre,mem_filter,q,i,if_false,mem_singleton]
    exact and_iff_right_of_imp fun w => w.symm ▸ j
  have o : x ∈ (P.collapse q).nodes := mem_image.mpr ⟨x,j,by simp [q,t]⟩
  simpa only [l,goal_one] using g {x} (singleton_subset_iff.mpr o)

theorem Valid.last (h : P.Valid) (f : forget D = P.edges) (m : x ∈ P.nodes)
    (n : ∀ y ∈ P.nodes, y ≠ x → net D {y} + P.off {y} = P.want y) : P.Solvable := by
  refine ⟨D,f,fun y j => ?_⟩
  by_cases t : y = x
  · subst y
    let l := fun v => net D {v} + P.off {v}
    have e : (∑ v ∈ P.nodes.erase x, l v) = ∑ v ∈ P.nodes.erase x, P.want v :=
      sum_congr rfl fun v k => n v (mem_erase.mp k).2 (mem_erase.mp k).1
    apply add_left_cancel (a := ∑ v ∈ P.nodes.erase x, l v)
    change _ + l x = _
    rw [sum_erase_add _ l m,e,sum_erase_add _ P.want m]
    simp only [l,sum_add_distrib,sum_net,net_full (f.symm ▸ h.ends),zero_add,off_one]
    exact h.balance.symm
  exact n y j t

end Task

end ModThree

end
end Xu
