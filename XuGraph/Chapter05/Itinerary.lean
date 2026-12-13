import XuGraph.Chapter02.WeightedPaths
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.MinMax
import Mathlib.Data.Finset.Max

namespace Xu.Salesman

open Finset
variable {V W : Type*} {x y z : V} {l r : List V}

def Visits (x : V) (l : List V) := (x :: l).Nodup ∧ ∀ v, v ∈ x :: l

theorem Visits.length [Fintype V] (u : Visits x l) : l.length + 1 = Fintype.card V := by
  classical
  have e : (x :: l).toFinset = univ := eq_univ_of_forall fun i => List.mem_toFinset.mpr (u.2 i)
  simpa only [List.toFinset_card_of_nodup u.1,card_univ,List.length_cons] using
    congrArg card e

theorem Visits.rotate (h : Visits x (l ++ y :: r)) : Visits y (r ++ x :: l) := by
  have e : ((x :: l) ++ (y :: r)).Perm ((y :: r) ++ (x :: l)) := List.perm_append_comm
  exact ⟨e.nodup_iff.mp h.1,fun i => e.mem_iff.mp (h.2 i)⟩

def shortcut [DecidableEq V] (x : V) (l : List V) :=
  (l.filter fun y => decide (y ≠ x)).reverse.dedup.reverse

theorem shortcut_sublist [DecidableEq V] (x : V) (l : List V) :
    (shortcut x l).Sublist l := by
  have a := (List.dedup_sublist (l.filter fun y => decide (y ≠ x)).reverse).reverse
  rw [List.reverse_reverse] at a
  exact a.trans List.filter_sublist

theorem shortcut_visits [DecidableEq V] (m : ∀ v, v ∈ x :: l) : Visits x (shortcut x l) := by
  constructor
  · simp [shortcut,List.nodup_cons,List.nodup_dedup]
  intro v
  rcases List.mem_cons.mp (m v) with rfl|t
  · exact List.mem_cons_self
  by_cases a : v = x
  · exact List.mem_cons.mpr (.inl a)
  simp [shortcut,t,a]

variable [AddCommMonoid W] {d : V → V → W}

def via (d : V → V → W) (x : V) (l : List V) (z : V) : W :=
  match l with
  | [] => d x z
  | y :: m => d x y + via d y m z

theorem split (d : V → V → W) (x y z : V) (l r : List V) :
    via d x (l ++ y :: r) z = via d x l y + via d y r z := by
  induction l generalizing x with
  | nil => rfl
  | cons a b ih => simp only [List.cons_append,via,ih,add_assoc]

theorem rotate (d : V → V → W) (x y : V) (l r : List V) :
    via d x (l ++ y :: r) x = via d y (r ++ x :: l) y := by
  rw [split,split,add_comm]

theorem reroot (d : V → V → W) (u : Visits x l) (z : V) :
    ∃ r, Visits z r ∧ via d z r z = via d x l x := by
  rcases List.mem_cons.mp (u.2 z) with rfl|t
  · exact ⟨l,u,rfl⟩
  obtain ⟨a,b,rfl⟩ := List.append_of_mem t
  exact ⟨_,u.rotate,(rotate d _ _ _ _).symm⟩

theorem reverse_via (s : ∀ x y, d x y = d y x) (x y : V) (l : List V) :
    via d y l.reverse x = via d x l y := by
  induction l generalizing x with
  | nil => exact s y x
  | cons a l ih => rw [List.reverse_cons,split,via,via,ih,s a x,add_comm]

variable [LinearOrder W]

structure Distances (d : V → V → W) : Prop where
  self : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  nonneg : ∀ x y, 0 ≤ d x y
  triangle : ∀ x y z, d x z ≤ d x y + d y z

def BestTour (d : V → V → W) (x : V) (l : List V) :=
  Visits x l ∧ ∀ y m, Visits y m → via d x l x ≤ via d y m y

theorem anchored_best (u : Visits x l)
    (h : ∀ m, Visits x m → via d x l x ≤ via d x m x) : BestTour d x l := by
  refine ⟨u,fun y m b => ?_⟩
  obtain ⟨a,t,s⟩ := reroot d b x
  exact (h a t).trans_eq s

theorem orders_iff [DecidableEq V] [Fintype V] :
    l ∈ (univ.erase x).toList.permutations' ↔ Visits x l := by
  rw [List.mem_permutations']
  constructor
  · intro t
    have m (v) : v ∈ l ↔ v ≠ x := by simp [t.mem_iff]
    refine ⟨List.nodup_cons.mpr ⟨fun h => m x |>.mp h <| rfl,t.nodup_iff.mpr
      (nodup_toList _)⟩,fun i => List.mem_cons.mpr ?_⟩
    exact (eq_or_ne i x).imp_right (m i).mpr
  intro u
  obtain ⟨a,b⟩ := List.nodup_cons.mp u.1
  rw [List.perm_ext_iff_of_nodup b (nodup_toList _)]
  intro i
  simp only [mem_toList,mem_erase,mem_univ,and_true]
  exact ⟨fun t e => a (e ▸ t),fun q => (List.mem_cons.mp (u.2 i)).resolve_left q⟩

def solve [DecidableEq V] (d : V → V → W) (x : V) (vs : List V) :=
  (vs.erase x).permutations'.argmin fun l => via d x l x

theorem solve_best [DecidableEq V] [Fintype V] (d : V → V → W) (x : V)
    (vs : List V) (all : vs.Nodup ∧ ∀ i, i ∈ vs) :
    ∃ l, solve d x vs = some l ∧ BestTour d x l := by
  have p : (vs.erase x).Perm (univ.erase x).toList := by
    rw [List.perm_ext_iff_of_nodup (all.1.erase _) (nodup_toList _)]
    intro i
    simp [List.Nodup.mem_erase_iff all.1,all.2]
  have e (a : List V) : a ∈ (vs.erase x).permutations' ↔ Visits x a := by
    rw [← orders_iff,List.mem_permutations',List.mem_permutations']
    exact ⟨fun t => t.trans p,fun t => t.trans p.symm⟩
  cases m : solve d x vs with
  | none =>
    have b : vs.erase x ∈ (vs.erase x).permutations' := List.mem_permutations'.mpr (.refl _)
    rw [List.argmin_eq_none.mp m] at b
    exact (List.not_mem_nil b).elim
  | some a =>
    have k := (List.argmin_eq_some_iff.mp m)
    exact ⟨_,rfl,anchored_best ((e a).mp k.1) fun r h => k.2.1 r ((e r).mpr h)⟩

theorem best_exists [Fintype V] (d : V → V → W) (x : V) : ∃ l, BestTour d x l := by
  classical
  obtain ⟨l,_,h⟩ := solve_best d x univ.toList ⟨nodup_toList _,by simp⟩
  exact ⟨l,h⟩

variable [IsOrderedCancelAddMonoid W]

theorem Distances.skip (m : Distances d) (x y z : V) (l : List V) :
    via d x l z ≤ d x y + via d y l z := by
  cases l with
  | nil => exact m.triangle _ _ _
  | cons a l =>
    rw [via,via,← add_assoc]
    exact add_le_add_left (m.triangle _ _ _) _

theorem Distances.shorten (m : Distances d) (s : l.Sublist r) (x z : V) :
    via d x l z ≤ via d x r z := by
  induction s generalizing x with
  | slnil => exact le_rfl
  | @cons a l r h ih =>
    rw [via]
    exact (ih x).trans (m.skip _ _ _ _)
  | cons₂ a h ih =>
    rw [via,via]
    exact add_le_add_right (ih _) _

theorem Distances.direct (m : Distances d) (x z : V) (l : List V) :
    d x z ≤ via d x l z := m.shorten (List.nil_sublist _) x z

end Xu.Salesman
