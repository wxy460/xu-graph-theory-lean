import XuGraph.Chapter06.KocholBase

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
open ModThree.Task
variable {P Q : ModThree.Task V} {L M : Multiset (Sym2 V)} {I J : Multiset (V × V)}

def Solved (P : ModThree.Task V) := ∃ D, forget D = P.edges ∧
  ∀ x ∈ P.nodes, project (net D {x} + P.off {x}) = 0

structure Ready (P : ModThree.Task V) : Prop where
  ends : Within P.edges P.nodes
  balance : project (P.off P.nodes) = 0
  top : P.total P.nodes = 0 ∨ P.total P.nodes = 4
  cuts : ∀ ⦃A⦄, Piece P.nodes A → 4 ≤ P.degree A

structure Obstruction (P : ModThree.Task V) : Prop extends Ready P where
  bad : ¬ Solved P
  less : ∀ Q : ModThree.Task V, Ready Q → Q.weight < P.weight → Solved Q

theorem smallest (h : Ready P) (n : ¬ Solved P) : ∃ Q : ModThree.Task V, Obstruction Q := by
  have a : ∃ i, ∃ Q : ModThree.Task V, Ready Q ∧ ¬ Solved Q ∧ Q.weight = i :=
    ⟨_,P,h,n,rfl⟩
  obtain ⟨H,g,b,t⟩ := Nat.find_spec a
  refine ⟨H,g,b,fun T d e => ?_⟩
  by_contra f
  exact e.not_ge (t.symm ▸ (Nat.find_min' a ⟨T,d,f,rfl⟩ : Nat.find a ≤ T.weight))

theorem any_darts (L : Multiset (Sym2 V)) : ∃ D, forget D = L := by
  induction L using Multiset.induction_on with
  | empty => exact ⟨0,forget_zero⟩
  | cons e L ih =>
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨D,d⟩ := ih
      exact ⟨(x,y) ::ₘ D,by simp [d]⟩

theorem Obstruction.many (h : Obstruction P) : 1 < #P.nodes := by
  by_contra! s
  obtain ⟨D,d⟩ := any_darts P.edges
  apply h.bad
  refine ⟨D,d,fun x m => ?_⟩
  have a : {x} = P.nodes :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simpa using s)
  rw [a,net_full (d.symm ▸ h.ends),zero_add,h.balance]

theorem Ready.last (h : Ready P) (f : forget I = P.edges) (m : x ∈ P.nodes)
    (n : ∀ y ∈ P.nodes, y ≠ x → project (net I {y} + P.off {y}) = 0) : Solved P := by
  refine ⟨I,f,fun y j => ?_⟩
  by_cases t : y = x
  · subst y
    let l := fun v => project (net I {v} + P.off {v})
    have e : (∑ v ∈ P.nodes.erase x, l v) = 0 :=
      sum_eq_zero fun v k => n v (mem_erase.mp k).2 (mem_erase.mp k).1
    change l x = _
    conv_lhs => rw [← zero_add (l x),← e,sum_erase_add _ l m]
    simp only [l,← map_sum,sum_add_distrib,sum_net,net_full (f.symm ▸ h.ends),zero_add,off_one]
    exact h.balance
  exact n y j t

theorem Obstruction.no_loop (h : Obstruction P) (x : V) : s(x,x) ∉ P.edges := by
  intro g
  obtain ⟨L,e⟩ := Multiset.exists_cons_of_mem g
  let Q := {P with edges := L}
  have d : Ready Q := by
    refine ⟨Within.rest (e ▸ h.ends),h.balance,h.top,?_⟩
    intro A a
    simpa [Q,degree,e] using h.cuts a
  obtain ⟨I,f,k⟩ := h.less Q d (by simp [ModThree.Task.weight,Q,e])
  apply h.bad
  refine ⟨(x,x) ::ₘ I,by rw [forget_cons,f];exact e.symm,fun y a => ?_⟩
  simpa using (show project (net I {y} + P.off {y}) = 0 from k y a)

theorem Obstruction.shrink (h : Obstruction P) (a : A ⊆ P.nodes) (s : 1 < #A) :
    ∃ D, forget D = P.edges ∧ project (net D A + P.off A) = 0 ∧
      ∀ x ∈ P.nodes, x ∉ A → project (net D {x} + P.off {x}) = 0 := by
  obtain ⟨z,b,y,c,n⟩ := one_lt_card.mp s
  let q := fun x => if x ∈ A then z else x
  have r : #(P.nodes.image q) < #P.nodes := by
    refine lt_of_le_of_ne card_image_le ?_
    intro e
    exact n (card_image_iff.mp e (a b) (a c) (by simp [q,c]))
  have v : Ready (P.collapse q) := by
    constructor
    · intro x y m
      obtain ⟨e,g,w⟩ := Multiset.mem_map.mp m
      induction e using Sym2.inductionOn with
      | _ i j =>
        obtain ⟨l,t⟩ := h.ends g
        have u : q i ∈ (P.collapse q).nodes := mem_image_of_mem _ l
        have o : q j ∈ (P.collapse q).nodes := mem_image_of_mem _ t
        rcases Sym2.eq_iff.mp (show s(q i,q j) = s(x,y) from w) with
          ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> assumption
    · rw [off_collapse,pre_all,h.balance]
    · rw [total_collapse,pre_all]
      exact h.top
    intro B u
    rw [degree,total_collapse,show (P.collapse q).edges = P.edges.map (Sym2.map q) from rfl,
      width_map q h.ends]
    exact h.cuts (pre_piece u)
  obtain ⟨J,f,g⟩ := h.less _ v (by
    simp only [ModThree.Task.weight,collapse,Multiset.card_map]
    exact Nat.add_lt_add_right r _)
  obtain ⟨D,i,rfl⟩ := retrieve q f
  have part (x : V) (m : x ∈ (P.collapse q).nodes) :
      project (net D (P.pre q {x}) + P.off (P.pre q {x})) = 0 := by
    have w := g x m
    rw [net_send _ (i.symm ▸ h.ends),off_collapse] at w
    exact w
  have m : z ∈ (P.collapse q).nodes := mem_image.mpr ⟨z,a b,by simp [q]⟩
  have e : P.pre q {z} = A := by
    ext x
    by_cases t : x ∈ A
    · simp [pre,q,t,a t]
    have p : x ≠ z := fun u => t (u.symm ▸ b)
    simp [pre,q,t,p]
  refine ⟨D,i,by rw [← e];exact part z m,?_⟩
  intro x j t
  have d : z ≠ x := fun w => t (w ▸ b)
  have l : P.pre q {x} = {x} := by
    ext u
    by_cases k : u ∈ A
    · have p : u ≠ x := fun w => t (w ▸ k)
      simp [pre,q,k,p,d]
    simp only [pre,mem_filter,q,k,if_false,mem_singleton]
    exact and_iff_right_of_imp fun w => w.symm ▸ j
  have o : x ∈ (P.collapse q).nodes := mem_image.mpr ⟨x,j,by simp [q,t]⟩
  simpa only [l] using part x o

theorem Obstruction.large (h : Obstruction P) (a : Piece P.nodes A) (s : 1 < #A) :
    5 ≤ P.degree A := by
  by_contra! t
  have u : P.degree A = 4 := by have := h.cuts a; omega
  obtain ⟨F,f,g,l⟩ := h.shrink a.1 s
  obtain ⟨D,H,rfl,d,b⟩ := split_off F A
  rw [forget_add] at f
  have v : Ready (P.inner A D H) := by
    constructor
    · exact d
    · rw [inner_off]
      rw [net_add,net_full d,zero_add,add_comm] at g
      exact g
    · have e := inner_degree f b (Subset.refl A)
      rw [degree,show (P.inner A D H).edges = forget D from rfl,d.full,zero_add] at e
      exact Or.inr (e.trans u)
    intro B k
    rw [inner_degree f b k.1]
    exact h.cuts ⟨k.1.trans a.1,k.2.1,fun z => k.2.2 (a.1.trans z)⟩
  have w : (P.inner A D H).weight < P.weight := by
    simp only [ModThree.Task.weight,ModThree.Task.inner,← f,Multiset.card_add]
    have := a.lt
    omega
  obtain ⟨I,i,k⟩ := h.less _ v w
  change forget I = forget D at i
  apply h.bad
  refine ⟨I + H,by rw [forget_add,i,f],?_⟩
  intro x m
  by_cases r : x ∈ A
  · have j := k x r
    rw [inner_off] at j
    rw [net_add,add_assoc,add_comm (net H _)]
    exact j
  have j := l x m r
  rw [net_add,net_outside d r] at j
  rw [net_add,net_outside (i.symm ▸ d : Within (forget I) A) r]
  exact j

end Kochol

end
end Xu
