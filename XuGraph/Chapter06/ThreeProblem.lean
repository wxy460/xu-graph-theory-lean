import XuGraph.Chapter06.ThreeDarts

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace ModThree

variable {V : Type*} {S A B : Finset V} {x y z : V}

structure Task (V : Type*) where
  nodes : Finset V
  edges : Multiset (Sym2 V)
  plus : V → ℕ
  minus : V → ℕ
  want : V → R

def Piece (S A : Finset V) := A ⊆ S ∧ A.Nonempty ∧ ¬ S ⊆ A

theorem Piece.lt (h : Piece S A) : #A < #S := card_lt_card ⟨h.1,h.2.2⟩

theorem Piece.compl (h : Piece S A) : Piece S (S \ A) := by
  obtain ⟨a,m⟩ := h.2.1
  exact ⟨sdiff_subset,sdiff_nonempty.mpr h.2.2,fun b => (mem_sdiff.mp (b (h.1 m))).2 m⟩

theorem piece_one (x : V) (m : x ∈ S) (s : 1 < #S) : Piece S {x} :=
  ⟨singleton_subset_iff.mpr m,singleton_nonempty _,fun h => (by simpa using card_le_card h : #S ≤ 1).not_gt s⟩

theorem sum_net (D : Multiset (V × V)) (A : Finset V) :
    ∑ x ∈ A, net D {x} = net D A := by
  simp [net,sum_sub_distrib]

namespace Task

variable {P Q : Task V}

def total (P : Task V) (A : Finset V) : ℕ := ∑ x ∈ A, (P.plus x + P.minus x)

def off (P : Task V) (A : Finset V) : R := ∑ x ∈ A, ((P.plus x : R) - P.minus x)

def goal (P : Task V) (A : Finset V) : R := ∑ x ∈ A, P.want x

def degree (P : Task V) (A : Finset V) := width P.edges A + P.total A

def Adequate (P : Task V) (A : Finset V) := 4 + gap (P.goal A) ≤ P.degree A

def Slack (P : Task V) (A : Finset V) := 6 + gap (P.goal A) ≤ P.degree A

def Short (P : Task V) (A : Finset V) := Piece P.nodes A ∧ ¬P.Adequate A

def Extends (P : Task V) (D : Multiset (V × V)) :=
  forget D = P.edges ∧ ∀ x ∈ P.nodes, net D {x} + P.off {x} = P.want x

def Solvable (P : Task V) := ∃ D, P.Extends D

structure Valid (P : Task V) : Prop where
  ends : Within P.edges P.nodes
  balance : P.goal P.nodes = P.off P.nodes
  top : P.total P.nodes ≤ 4 + gap (P.goal P.nodes)
  parity : ∀ A ⊆ P.nodes, P.degree A % 2 = gap (P.goal A) % 2
  exempt : ∀ ⦃A⦄, P.Short A → ∃ x, A = {x} ∧ P.want x = 0
  unique : ∀ ⦃A B⦄, P.Short A → P.Short B → A = B

@[simp] theorem goal_one (P : Task V) (x : V) : P.goal {x} = P.want x := by simp [goal]

@[simp] theorem total_one (P : Task V) (x : V) :
    P.total {x} = P.plus x + P.minus x := by simp [total]

@[simp] theorem off_one (P : Task V) (x : V) :
    P.off {x} = P.plus x - (P.minus x : R) := by simp [off]

theorem Extends.parts {D : Multiset (V × V)} (h : P.Extends D) (a : A ⊆ P.nodes) :
    net D A + P.off A = P.goal A := by
  unfold goal
  rw [← sum_net,off,← sum_add_distrib]
  exact sum_congr rfl (fun x m => by simpa using h.2 x (a m))

theorem Valid.big (h : P.Valid) (w : Piece P.nodes A) (n : 1 < #A) : P.Adequate A := by
  by_contra t
  obtain ⟨x,rfl,_⟩ := h.exempt ⟨w,t⟩
  simp at n

theorem Valid.single (h : P.Valid) (w : Piece P.nodes {x}) (n : P.want x ≠ 0) :
    P.Adequate {x} := by
  by_contra t
  obtain ⟨y,u,v⟩ := h.exempt ⟨w,t⟩
  exact n ((congrArg P.want (singleton_inj.mp u)).trans v)

theorem Valid.seven (h : P.Valid) : P.total P.nodes ≤ 7 :=
  h.top.trans (Nat.add_le_add_left (gap_le _) _)

theorem Valid.tight (h : P.Valid) (a : A ⊆ P.nodes) (n : ¬ P.Slack A) :
    P.degree A ≤ 4 + gap (P.goal A) :=
  le_of_not_gt fun e => n (multiple _ _ (h.parity A a) e)

theorem plain (w : Within P.edges P.nodes) (b : P.goal P.nodes = P.off P.nodes)
    (t : P.total P.nodes ≤ 4 + gap (P.goal P.nodes))
    (p : ∀ A ⊆ P.nodes, P.degree A % 2 = gap (P.goal A) % 2)
    (a : ∀ A, Piece P.nodes A → P.Adequate A) : P.Valid :=
  ⟨w,b,t,p,fun _ h => (h.2 (a _ h.1)).elim,fun _ _ h _ => (h.2 (a _ h.1)).elim⟩

theorem small (h : P.Valid) (s : #P.nodes ≤ 1) : P.Solvable := by
  have orient : ∀ L : Multiset (Sym2 V), ∃ D, forget D = L := by
    intro L
    induction L using Multiset.induction_on with
    | empty => exact ⟨0,forget_zero⟩
    | cons e L ih =>
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨D,d⟩ := ih
        exact ⟨(x,y) ::ₘ D,by simp [d]⟩
  obtain ⟨D,d⟩ := orient P.edges
  refine ⟨D,d,fun x m => ?_⟩
  have a : {x} = P.nodes :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr m) (by simpa using s)
  have e := congrArg P.goal a
  rw [goal_one,h.balance] at e
  rw [a,e,net_full (d.symm ▸ h.ends),zero_add]

end Task

end ModThree

end
end Xu
