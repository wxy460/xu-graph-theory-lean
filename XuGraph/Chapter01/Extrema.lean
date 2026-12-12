import XuGraph.Chapter01.Degrees
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open Finset
namespace Xu
variable {V E : Type*} [Fintype E] [DecidableEq V]

def UGraph.HasDegree (G : UGraph V E) (x : V) (d : ℕ) := G.degree x = d

def UGraph.minEdgeDegree [Nonempty E] (G : UGraph V E) := univ.inf' univ_nonempty G.edgeDegree

variable [Fintype V]

def minValue (h : Nonempty V) (f : V → ℕ) := univ.inf' univ_nonempty f

def maxValue (h : Nonempty V) (f : V → ℕ) := univ.sup' univ_nonempty f

namespace UGraph
variable (G : UGraph V E)

def minDegree := minValue G.vertices G.degree

def maxDegree := maxValue G.vertices G.degree

theorem average_bounds :
    G.order * G.minDegree ≤ 2 * G.size ∧ 2 * G.size ≤ G.order * G.maxDegree := by
  rw [← G.handshaking]
  have lower : ∀ x ∈ univ, G.minDegree ≤ G.degree x := fun x hx => inf'_le G.degree hx
  have upper : ∀ x ∈ univ, G.degree x ≤ G.maxDegree := fun x hx => le_sup' G.degree hx
  simpa only [card_univ, smul_eq_mul, order] using
    And.intro (card_nsmul_le_sum univ _ _ lower) (sum_le_card_nsmul univ _ _ upper)

theorem part_degree (p : V → Bool) (hp : G.Bipartition p) (b : Bool) :
    ∑ x with p x = b, G.degree x = G.size := by
  have one (e : E) : (∑ x with p x = b, multiplicity x (G.ends e)) = 1 := by
    have ne : ∀ x y, G.ends e = s(x,y) → p x ≠ p y :=
      fun x y eq => hp.2 x y ⟨e,eq⟩
    generalize G.ends e = z at ne ⊢
    induction z using Sym2.inductionOn with
    | _ x y =>
      have n := ne x y rfl
      simp [multiplicity, sum_add_distrib]
      cases a : p x <;> cases c : p y <;> cases b <;> simp_all
  unfold degree
  rw [sum_comm]
  simp [one, size]

theorem regular_parts {p : V → Bool} (hp : G.Bipartition p)
    {k : ℕ} (hk : 0 < k) (h : G.Regular k) :
    #{x | p x = true} = #{x | p x = false} := by
  have e := (G.part_degree p hp true).trans (G.part_degree p hp false).symm
  simp only [h _, sum_const, smul_eq_mul] at e
  exact Nat.eq_of_mul_eq_mul_right hk e

end UGraph

namespace DGraph
variable (D : DGraph V E)

def minOut := minValue D.vertices D.outDegree
def maxOut := maxValue D.vertices D.outDegree
def minIn := minValue D.vertices D.inDegree
def maxIn := maxValue D.vertices D.inDegree
def minDegree := min D.minOut D.minIn
def maxDegree := max D.maxOut D.maxIn

end DGraph

omit [DecidableEq V] in
theorem repeated_degree [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ x y, x ≠ y ∧ G.degree x = G.degree y := by
  classical
  by_contra! h
  let n := Fintype.card V
  have hn : 1 < n := Fintype.one_lt_card
  let f : V → Fin n := fun x => ⟨G.degree x, G.degree_lt_card_verts x⟩
  have inj : Function.Injective f := by
    intro x y ex
    exact by_contra fun ne => h x y ne (congrArg Fin.val ex)
  have surj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, (Fintype.card_fin n).symm⟩).2
  obtain ⟨x, hx⟩ := surj ⟨0, by omega⟩
  obtain ⟨y, hy⟩ := surj ⟨n-1, by omega⟩
  have zero : G.degree x = 0 := congrArg Fin.val hx
  have full : G.degree y = n - 1 := congrArg Fin.val hy
  have ne : x ≠ y := by rintro rfl; omega
  have eq : G.neighborFinset y = univ.erase y := by
    apply eq_of_subset_of_card_le
    · intro v hv
      exact mem_erase.mpr ⟨fun e => G.notMem_neighborFinset_self y (e ▸ hv), mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, G.card_neighborFinset_eq_degree, full]
  have yx := (G.mem_neighborFinset y x).mp (eq.symm ▸ mem_erase.mpr ⟨ne, mem_univ _⟩)
  have := (G.degree_pos_iff_exists_adj x).mpr ⟨y, yx.symm⟩
  omega

end Xu
