import XuGraph.Chapter06.ThreeProblem

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}
namespace Task
variable {P Q : Task V} {D H : Multiset (V × V)} {L M : Multiset (Sym2 V)}

def pre (P : Task V) (q : V → V) (A : Finset V) :=
  P.nodes.filter fun x => q x ∈ A

def gather {M : Type*} [AddCommMonoid M] (S : Finset V) (q : V → V) (f : V → M) (y : V) :=
  ∑ x ∈ S, if q x = y then f x else 0

theorem gather_sum {M : Type*} [AddCommMonoid M] (P : Task V) (q : V → V)
    (f : V → M) (A : Finset V) :
    ∑ y ∈ A, gather P.nodes q f y = ∑ x ∈ P.pre q A, f x := by
  rw [pre,sum_filter]
  unfold gather
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp

def collapse (P : Task V) (q : V → V) : Task V where
  nodes := P.nodes.image q
  edges := P.edges.map (Sym2.map q)
  plus := gather P.nodes q P.plus
  minus := gather P.nodes q P.minus
  want := gather P.nodes q P.want

variable {q : V → V}

@[simp] theorem goal_collapse (P : Task V) (q : V → V) (A : Finset V) :
    (P.collapse q).goal A = P.goal (P.pre q A) := gather_sum _ _ _ _

@[simp] theorem total_collapse (P : Task V) (q : V → V) (A : Finset V) :
    (P.collapse q).total A = P.total (P.pre q A) := by
  simp only [total,collapse,sum_add_distrib,gather_sum]

@[simp] theorem off_collapse (P : Task V) (q : V → V) (A : Finset V) :
    (P.collapse q).off A = P.off (P.pre q A) := by
  simp only [off,collapse,sum_sub_distrib,← Nat.cast_sum,gather_sum]

theorem width_map (q : V → V) (h : Within L S) (A : Finset V) :
    width (L.map (Sym2.map q)) A = width L (S.filter fun x => q x ∈ A) := by
  unfold width
  rw [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro m
    obtain ⟨a,b⟩ := h m
    simp [a,b]

theorem Valid.collapsed_degree (h : P.Valid) (q : V → V) (A : Finset V) :
    (P.collapse q).degree A = P.degree (P.pre q A) := by
  rw [degree,total_collapse]
  exact congrArg (· + _) (width_map q h.ends _)

theorem pre_all (P : Task V) (q : V → V) : P.pre q (P.collapse q).nodes = P.nodes :=
  filter_true_of_mem fun _ m => mem_image_of_mem _ m

theorem image_pre (h : A ⊆ (P.collapse q).nodes) : (P.pre q A).image q = A := by
  ext y
  simp only [pre,mem_image,mem_filter]
  constructor
  · rintro ⟨x,⟨_,m⟩,rfl⟩
    exact m
  intro m
  obtain ⟨x,i,rfl⟩ := mem_image.mp (h m)
  exact ⟨x,⟨i,m⟩,rfl⟩

theorem pre_piece (a : Piece (P.collapse q).nodes A) : Piece P.nodes (P.pre q A) := by
  have eq := image_pre a.1
  refine ⟨filter_subset _ _,?_,?_⟩
  · exact image_nonempty.mp (eq.symm ▸ a.2.1)
  intro u
  apply a.2.2
  rw [← eq]
  exact image_mono q u

theorem Valid.pre_short (h : P.Valid) (a : (P.collapse q).Short A) : P.Short (P.pre q A) := by
  refine ⟨pre_piece a.1,?_⟩
  intro t
  apply a.2
  rwa [Adequate,goal_collapse,h.collapsed_degree]

theorem Valid.collapse (h : P.Valid) (q : V → V) : (P.collapse q).Valid := by
  constructor
  · intro x y m
    obtain ⟨e,g,w⟩ := Multiset.mem_map.mp m
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨a,b⟩ := h.ends g
      have u : q i ∈ (P.collapse q).nodes := mem_image_of_mem _ a
      have v : q j ∈ (P.collapse q).nodes := mem_image_of_mem _ b
      rcases Sym2.eq_iff.mp (show s(q i,q j) = s(x,y) from w) with
        ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor <;> assumption
  · rw [goal_collapse,off_collapse,pre_all,h.balance]
  · rw [goal_collapse,total_collapse,pre_all]
    exact h.top
  · intro A _
    rw [h.collapsed_degree,goal_collapse]
    exact h.parity _ (filter_subset _ _)
  · intro A a
    obtain ⟨x,e,u⟩ := h.exempt (h.pre_short a)
    have j : A = {q x} := by rw [← image_pre (P := P) (q := q) a.1.1,e,image_singleton]
    refine ⟨_,j,?_⟩
    rw [← goal_one,← j,goal_collapse,e,goal_one,u]
  intro A B a b
  have k := h.unique (h.pre_short a) (h.pre_short b)
  exact (image_pre a.1.1).symm.trans ((congrArg (image q) k).trans (image_pre b.1.1))

theorem pull_back (h : P.Valid) (m : (P.collapse q).Solvable) :
    ∃ H, forget H = P.edges ∧ ∀ A ⊆ (P.collapse q).nodes,
      net H (P.pre q A) + P.off (P.pre q A) = P.goal (P.pre q A) := by
  obtain ⟨D,a⟩ := m
  obtain ⟨H,eq,t⟩ := retrieve q a.1
  refine ⟨H,eq,fun A k => ?_⟩
  have g := a.parts k
  rw [← t,net_send q (eq.symm ▸ h.ends),goal_collapse,off_collapse] at g
  exact g

end Task

end ModThree

end
end Xu
