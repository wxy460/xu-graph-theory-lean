import XuGraph.Chapter01.Moore
import XuGraph.Chapter01.Tournaments
import XuGraph.Chapter01.Examples

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V} {k : ℕ}

theorem Chain.realize_level (h : distance R x y = k) (i : ℕ) (le : i ≤ k) :
    ∃ v, distance R v y = i := by
  induction k generalizing x with
  | zero => exact ⟨x,by rwa [Nat.eq_zero_of_le_zero le]⟩
  | succ k ih =>
    by_cases eq : i = k+1
    · exact ⟨x,by rwa [eq]⟩
    obtain ⟨z,_,hz⟩ := next_shorter h
    exact ih hz (by omega)

theorem Chain.diameter_singleton [Subsingleton V] (R : E → V → V → Prop) :
    diameter R = 0 := by
  refine le_antisymm (diameter_le.mpr ?_) bot_le
  exact fun x y => (distance_zero.mpr (Subsingleton.elim x y)).le

namespace UGraph
variable (G : UGraph V E) [Fintype V]

theorem labels (hd : G.diameter = k) :
    ∃ l : V → ℕ, (∀ x y, G.Adj x y → l x ≤ l y + 1) ∧ (∀ i ≤ k, ∃ x, l x = i) := by
  obtain ⟨u,y,h⟩ := Chain.diametral (fun e a b => G.ends e = s(a,b)) G.vertices
  let l (x : V) := (G.distance x y).toNat
  have hl (x : V) : (l x : ℕ∞) = G.distance x y :=
    ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top k) (Chain.diameter_le.mp hd.le x y))
  refine ⟨l,?_,?_⟩
  · intro a b adj
    rw [← ENat.coe_le_coe,Nat.cast_add,Nat.cast_one,hl,hl,add_comm]
    have one : G.distance a b ≤ 1 := Chain.distance_one.mpr (.inr adj)
    exact (Chain.triangle _ a b y).trans (add_le_add_left one _)
  · intro i hi
    obtain ⟨x,hx⟩ := Chain.realize_level (h.trans hd) i hi
    exact ⟨x,Nat.cast_injective ((hl x).trans hx)⟩

variable [DecidableEq V] [Fintype E]

theorem spaced_neighborhoods (s : G.Simple) (hd : G.diameter = k) :
    (k/3 + 1) * (G.minDegree + 1) ≤ G.order := by
  classical
  obtain ⟨l,step,surj⟩ := G.labels hd
  let I := Fin (k/3 + 1)
  choose f hf using fun i : I => surj (3 * i.val) (by have := i.isLt; omega)
  let H := G.toSimpleGraph s
  let B (i : I) := insert (f i) (H.neighborFinset (f i))
  have near (i : I) (v : V) (a : v ∈ B i) : 3*i.val ≤ l v + 1 ∧ l v ≤ 3*i.val + 1 := by
    rw [← hf]
    rcases mem_insert.mp a with rfl | a
    · omega
    have adj : G.Adj (f i) v := (H.mem_neighborFinset _ _).mp a
    exact ⟨step _ _ adj,step _ _ (G.adj_symm adj)⟩
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint B := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro v a b
    have := near i v a
    have := near j v b
    exact ne (Fin.ext (by omega))
  have big (i : I) (_ : i ∈ univ) : G.minDegree + 1 ≤ #(B i) := by
    have lo : G.minDegree ≤ G.degree (f i) := inf'_le _ (mem_univ _)
    rw [G.simple_degree s] at lo
    unfold B
    rw [card_insert_of_notMem (by simp),H.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right lo 1
  have le := card_nsmul_le_sum univ _ _ big
  rw [← card_biUnion dis,card_univ,Fintype.card_fin,smul_eq_mul] at le
  exact le.trans (card_le_univ _)

theorem diameter_minDegree (s : G.Simple) (hd : G.diameter = k) :
    k * (G.minDegree + 1) ≤ 3 * G.order := by
  calc
    _ ≤ (3 * (k/3+1)) * (G.minDegree+1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (G.spaced_neighborhoods s hd)

end UGraph

def sixParallel : UGraph Bool (Fin 6) := ⟨inferInstance,fun _ => s(false,true)⟩

theorem sixParallel_counterexample :
    sixParallel.Connected ∧ sixParallel.diameter = 1 ∧ sixParallel.minDegree = 6 ∧
    3 * sixParallel.order < 1 * (sixParallel.minDegree + 1) := by
  have d : sixParallel.diameter = 1 := by
    apply sixParallel.diameter_one.mpr
    intro x y ne
    cases x <;> cases y <;> first | contradiction | exact ⟨0,rfl⟩ | exact ⟨0,Sym2.eq_swap ..⟩
  have deg : sixParallel.minDegree = 6 := by decide +kernel
  exact ⟨sixParallel.diameter_finite.mp (by simp [d]),d,deg,by rw [deg]; decide⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem petersen_moore : petersen.Moore 3 2 := by
  have deg : petersen.maxDegree = 3 := by decide +kernel
  have near : ∀ x y, x = y ∨ petersen.Adj x y ∨ ∃ z, petersen.Adj x z ∧ petersen.Adj z y := by
    unfold UGraph.Adj
    decide +kernel
  refine ⟨⟨deg,Chain.diameter_le.mpr ?_⟩,petersen_counts.1.trans (by decide)⟩
  intro x y
  have two : ((2 : ℕ) : ℕ∞) = 1+1 := by norm_num
  rw [two]
  rcases or_assoc.mpr (near x y) with a | ⟨z,b,c⟩
  · exact (Chain.distance_one.mpr a).trans (le_add_self)
  · exact (Chain.triangle _ x z y).trans
      (add_le_add (Chain.distance_one.mpr (.inr b)) (Chain.distance_one.mpr (.inr c)))

end Xu

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E)

theorem adjacent_distance {x y : V} (a : G.Adj x y) (z : V) :
    G.distance x z ≤ G.distance y z + 1 ∧ G.distance y z ≤ G.distance x z + 1 := by
  have aux (u v : V) (e : G.Adj u v) : G.distance u z ≤ G.distance v z + 1 := by
    rw [add_comm]
    have one : G.distance u v ≤ 1 := Chain.distance_one.mpr (.inr e)
    exact (Chain.triangle _ u v z).trans (add_le_add_left one _)
  exact ⟨aux _ _ a,aux _ _ (G.adj_symm a)⟩

end Xu.UGraph
