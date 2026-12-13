import XuGraph.Chapter04.RealizationBounds
import Mathlib.Data.Finset.Sum
import Mathlib.Order.Interval.Finset.Fin

namespace Xu.Parameters
open Finset Sum
open scoped Classical
noncomputable section

abbrev Points (d b : ℕ) := Fin (d+1) ⊕ Fin (b+1)
abbrev Links (d b : ℕ) := Fin (d+1) → Fin (b+1) → Prop

namespace Links
variable {d b k : ℕ} (R : Links d b)

def relation : Points d b → Points d b → Prop
  | inl x, inl y => x ≠ y
  | inr x, inr y => x ≠ y
  | inl x, inr y => R x y
  | inr y, inl x => R x y

def cliques : SimpleGraph (Points d b) where
  Adj := R.relation
  symm := by intro a c; cases a <;> cases c <;> simp [relation,ne_comm]
  loopless := ⟨by intro a;cases a <;> simp [relation]⟩

def graph := UGraph.asGraph R.cliques

theorem order : R.graph.order = d + b + 2 := by
  simp [UGraph.order,Points]
  omega

theorem simple : R.graph.Simple := UGraph.asGraph_simple _

theorem adjacent (x y) : R.graph.Adj x y ↔ R.relation x y := UGraph.asGraph_adj _ _ _

def A (d b : ℕ) : Finset (Points d b) := univ.disjSum ∅
def B (d b : ℕ) : Finset (Points d b) := (∅ : Finset (Fin (d+1))).disjSum univ

theorem left_degree (x : Fin (d+1)) :
    R.graph.degree (.inl x) = d + #{y | R x y} := by
  have f : R.graph.nbr (.inl x) = (univ.erase x).disjSum (univ.filter (R x)) := by
    ext v
    cases v <;> simp [R.graph.nbr_mem,R.adjacent,relation,ne_comm]
  rw [← R.graph.nbr_size R.simple,f,card_disjSum,card_erase_of_mem (mem_univ _),card_fin,Nat.add_sub_cancel]

theorem right_degree (y : Fin (b+1)) :
    R.graph.degree (.inr y) = #{x | R x y} + b := by
  have f : R.graph.nbr (.inr y) =
      (univ.filter (fun x => R x y)).disjSum (univ.erase y) := by
    ext v
    cases v <;> simp [R.graph.nbr_mem,R.adjacent,relation,ne_comm]
  rw [← R.graph.nbr_size R.simple,f,card_disjSum,card_erase_of_mem (mem_univ _),card_fin,Nat.add_sub_cancel]

def Limited (k : ℕ) := ∀ x y, R x y → x.val < k

theorem minimum (p : k ≤ d) (m : R.Limited k)
    (h : ∀ y, d ≤ #{x | R x y} + b) : R.graph.minDegree = d := by
  have e : univ.filter (R (Fin.last d)) = ∅ :=
    filter_eq_empty_iff.mpr fun y _ r => (m _ _ r).not_ge p
  apply le_antisymm
  · exact (inf'_le R.graph.degree (mem_univ (.inl (Fin.last d)))).trans
      (by rw [R.left_degree,e];simp)
  apply le_inf' univ_nonempty
  rintro (x|y) _
  · rw [R.left_degree]
    exact Nat.le_add_right _ _
  rw [R.right_degree]
  exact h y

theorem upper (p : k ≤ d) (m : R.Limited k) : R.graph.vertexConnectivity ≤ k := by
  let z : Fin (d+1) := ⟨k,by omega⟩
  let T : Finset (Points d b) := (Ici z).disjSum ∅
  have g : Chain.Gap R.graph.step T (B d b) := by
    refine ⟨⟨inl z,by simp [T]⟩,⟨inr 0,by simp [B]⟩,disjoint_left.mpr ?_,?_⟩
    · rintro (x|y) <;> simp [B,T]
    rintro (x|y) i (u|v) j a <;> simp [B,T] at i j
    have t : R x v := (R.adjacent _ _).mp a
    exact (m x v t).not_ge i
  have u := g.bound
  rw [show Fintype.card (Points d b) = _ from R.order,← UGraph.vertexConnectivity] at u
  simp only [T,B,card_disjSum,card_empty,card_fin,Fin.card_Ici,z] at u
  omega

def Survives (k : ℕ) :=
  ∀ S : Finset (Points d b), S.card < k → ∀ x, inl x ∉ S → ∀ y, inr y ∉ S →
  ∃ u v, inl u ∉ S ∧ inr v ∉ S ∧ R u v

theorem lower (p : k ≤ d) (m : R.Survives k) : R.graph.KConnected k := by
  refine R.graph.k_joined.mpr ⟨by rw [R.order];omega,fun S b P st => ?_⟩
  have left (x y) (i : inl x ∉ S) (j : inl y ∉ S) : P (inl x) ↔ P (inl y) := by
    by_cases t : x = y
    · rw [t]
    exact st _ i _ j ((R.adjacent _ _).mpr t)
  have right (x y) (i : inr x ∉ S) (j : inr y ∉ S) : P (inr x) ↔ P (inr y) := by
    by_cases t : x = y
    · rw [t]
    exact st _ i _ j ((R.adjacent _ _).mpr t)
  have across (x y) (i : inl x ∉ S) (j : inr y ∉ S) : P (inl x) ↔ P (inr y) := by
    obtain ⟨u,v,a,c,w⟩ := m S b x i y j
    exact (left x u i a).trans ((st _ a _ c ((R.adjacent _ _).mpr w)).trans (right v y c j))
  rintro (x|y) i (u|v) j
  · exact (left x u i j).mp
  · exact (across x v i j).mp
  · exact (across u y j i).mpr
  exact (right y v i j).mp

end Links
end
end Xu.Parameters
