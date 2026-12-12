import XuGraph.Chapter01.HamiltonOre

namespace Xu.Hamilton
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} [Fintype V] {G H K : SimpleGraph V} {x y : V}

def Closed (G : SimpleGraph V) :=
  ∀ x y, x ≠ y → Fintype.card V ≤ G.degree x + G.degree y → G.Adj x y

inductive Additions (G : SimpleGraph V) : SimpleGraph V → Prop
  | start : Additions G G
  | step {H : SimpleGraph V} {x y : V} (before : Additions G H)
      (ne : x ≠ y) (missing : ¬ H.Adj x y) (high : Fintype.card V ≤ H.degree x + H.degree y) :
      Additions G (H ⊔ edge x y)

def IsClosure (G H : SimpleGraph V) := Additions G H ∧ Closed H

theorem Additions.le (a : Additions G H) : G ≤ H := by
  induction a with
  | start => exact le_rfl
  | step _ _ _ _ ih => exact ih.trans le_sup_left

theorem Additions.le_closed (a : Additions G H) (le : G ≤ K) (closed : Closed K) : H ≤ K := by
  induction a with
  | start => exact le
  | @step J u v _ ne _ high ih =>
    have adj := closed u v ne (high.trans (add_le_add
      (degree_le_of_le ih) (degree_le_of_le ih)))
    refine sup_le ih ?_
    intro x y xy
    rcases (edge_adj ..).mp xy with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact adj
    exact adj.symm

theorem closure_unique (G : SimpleGraph V) : ∃! H, IsClosure G H := by
  let S := {H : SimpleGraph V | Additions G H}
  obtain ⟨H,a,max⟩ := S.toFinite.exists_maximal ⟨G,.start⟩
  have c : Closed H := by
    intro x y ne high
    by_contra miss
    have le : H ⊔ edge x y ≤ H := max (Additions.step a ne miss high) le_sup_left
    exact miss (le ((sup_adj ..).mpr (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))))
  have h : Additions G H := a
  exact ⟨H,⟨h,c⟩,fun _ k => le_antisymm (k.1.le_closed h.le c) (h.le_closed k.1.le k.2)⟩

noncomputable def closure (G : SimpleGraph V) := (closure_unique G).exists.choose

theorem closure_spec (G : SimpleGraph V) : IsClosure G (closure G) :=
  (closure_unique G).exists.choose_spec

theorem eligible_order (ne : x ≠ y) (no : ¬ G.Adj x y)
    (high : Fintype.card V ≤ G.degree x + G.degree y) : 3 ≤ Fintype.card V := by
  by_contra low
  have eq : ({x,y} : Finset V) = univ := eq_of_subset_of_card_le (subset_univ _)
    (by rw [card_pair ne,card_univ];omega)
  have all (z : V) : z = x ∨ z = y := by
    have m := mem_univ z
    rwa [← eq,mem_insert,mem_singleton] at m
  have zx : G.degree x = 0 := by
    rw [degree_eq_zero_iff_notMem_support,mem_support]
    rintro ⟨a,m⟩
    rcases all a with rfl|rfl
    · exact m.ne rfl
    exact no m
  have zy : G.degree y = 0 := by
    rw [degree_eq_zero_iff_notMem_support,mem_support]
    rintro ⟨a,m⟩
    rcases all a with rfl|rfl
    · exact no m.symm
    exact m.ne rfl
  have n := congrArg card eq
  rw [card_pair ne,card_univ] at n
  omega

def OreCondition (G : SimpleGraph V) :=
  ∀ x y, x ≠ y → ¬G.Adj x y → Fintype.card V ≤ G.degree x + G.degree y

def DiracCondition (G : SimpleGraph V) := Fintype.card V ≤ 2 * G.minDegree

theorem dirac_implies_ore (h : DiracCondition G) : OreCondition G := by
  intro x y _ _
  rw [DiracCondition,two_mul] at h
  exact h.trans (add_le_add (G.minDegree_le_degree x) (G.minDegree_le_degree y))

theorem ore_closure (h : OreCondition G) : closure G = ⊤ := by
  obtain ⟨a,c⟩ := closure_spec G
  apply top_unique
  intro x y ne
  by_cases m : G.Adj x y
  · exact a.le m
  exact c x y ne.ne ((h x y ne.ne m).trans
    (add_le_add (degree_le_of_le a.le) (degree_le_of_le a.le)))

variable [Nonempty V]

theorem Additions.preserve (a : Additions G H) : HasCycle H ↔ HasCycle G := by
  induction a with
  | start => rfl
  | step _ ne no high ih => exact (insert_iff (eligible_order ne no high) high).trans ih

theorem closure_iff (G : SimpleGraph V) : HasCycle G ↔ HasCycle (closure G) :=
  (closure_spec G).1.preserve.symm

theorem ore (n : 3 ≤ Fintype.card V) (h : OreCondition G) : HasCycle G := by
  rw [closure_iff,ore_closure h]
  exact complete n fun _ _ ne => ne

theorem dirac (n : 3 ≤ Fintype.card V) (h : DiracCondition G) : HasCycle G :=
  ore n (dirac_implies_ore h)

end Xu.Hamilton
