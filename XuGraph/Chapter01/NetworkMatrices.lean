import XuGraph.Chapter01.MatrixWalks
import XuGraph.Chapter01.Networks

namespace Xu
open Matrix Finset

namespace DGraph

variable {V E : Type*} (D : DGraph V E) [DecidableEq V] [Fintype E]

theorem adjacency_of_injective (inj : Function.Injective D.ends) (x y : V)
    (h : D.Arc x y) : D.adjMatrix x y = 1 := by
  obtain ⟨a,s⟩ := h
  simp only [adjMatrix,of_apply]
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · exact if_pos s
  intro b _ ne
  exact if_neg fun e => ne (inj (e.trans s.symm))

variable [DecidableEq E] [Nonempty E]

theorem line_entry (a b : E) :
    D.line.adjMatrix a b = if D.head a = D.tail b then 1 else 0 := by
  split
  next eq => exact D.line.adjacency_of_injective Subtype.val_injective _ _ (D.line_arc.mpr eq)
  next ne => exact Nat.eq_zero_of_not_pos fun p => ne (D.line_arc.mp ((D.line.adj_pos _ _).mp p))

theorem power_line [Fintype V] (n : ℕ) (a b : E) :
    (D.line.adjMatrix ^ (n+1)) a b = (D.adjMatrix ^ n) (D.head a) (D.tail b) := by
  induction n generalizing b with
  | zero => rw [pow_zero,one_apply,pow_one,D.line_entry]
  | succ n ih =>
    rw [D.line.power_entry,D.power_entry]
    simp only [ih,D.line_entry,D.adj_entry,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    by_cases eq : D.head e = D.tail b <;> simp [eq]

end DGraph

theorem StrongDigraph.iterate_power (X : StrongDigraph) (m n : ℕ)
    (h : ∀ x y, (X.graph.adjMatrix ^ m) x y = 1) (x y : (X.iterate n).V) :
    ((X.iterate n).graph.adjMatrix ^ (m+n)) x y = 1 := by
  induction n with
  | zero => exact h x y
  | succ n ih =>
    change ((X.iterate n).graph.line.adjMatrix ^ (m+n+1)) x y = 1
    rw [DGraph.power_line]
    exact ih _ _

theorem StrongDigraph.iterate_power_pair (X : StrongDigraph) (n : ℕ)
    (h : ∀ x y, X.graph.adjMatrix x y + (1 : Matrix X.V X.V ℕ) x y = 1)
    (x y : (X.iterate n).V) :
    ((X.iterate n).graph.adjMatrix ^ (n+1)) x y +
      ((X.iterate n).graph.adjMatrix ^ n) x y = 1 := by
  induction n with
  | zero => rw [pow_one,pow_zero]; exact h x y
  | succ n ih =>
    change ((X.iterate n).graph.line.adjMatrix ^ (n+1+1)) x y +
      ((X.iterate n).graph.line.adjMatrix ^ (n+1)) x y = 1
    rw [DGraph.power_line,DGraph.power_line]
    exact ih _ _

theorem deBruijn_power {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijn d n hd hn).graph.adjMatrix ^ n = Matrix.of (fun _ _ => 1) := by
  have h (x y : (floweredBase d hd).V) :
      ((floweredBase d hd).graph.adjMatrix ^ 1) x y = 1 := by
    rw [pow_one]
    exact DGraph.adjacency_of_injective _ (fun _ _ eq => eq) x y ⟨(x,y),rfl⟩
  ext x y
  have eq := (floweredBase d hd).iterate_power 1 (n-1) h x y
  rw [Nat.add_sub_of_le hn] at eq
  exact eq

theorem kautz_power {d n : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n) :
    let A := (kautz d n hd hn).graph.adjMatrix
    A ^ n + A ^ (n-1) = Matrix.of (fun _ _ => 1) := by
  have h (x y : Fin (d+1)) :
      (completeDigraph d).adjMatrix x y + (1 : Matrix (Fin (d+1)) (Fin (d+1)) ℕ) x y = 1 := by
    rw [one_apply]
    split
    next eq =>
      subst y
      have z : (completeDigraph d).adjMatrix x x = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro p
        obtain ⟨a,s⟩ := ((completeDigraph d).adj_pos _ _).mp p
        exact a.property (congrArg Prod.fst s |>.trans (congrArg Prod.snd s).symm)
      rw [z,zero_add]
    next ne =>
      rw [Nat.add_zero]
      exact DGraph.adjacency_of_injective _ Subtype.val_injective x y
        ((complete_digraph d).2 x y ne)
  intro A
  ext x y
  have eq := (kautzBase d hd).iterate_power_pair (n-1) h x y
  rw [Nat.sub_add_cancel hn] at eq
  exact eq

end Xu
