import XuGraph.Chapter07.NetworkFaults
import XuGraph.Chapter01.LineGraph

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem ports (G : UGraph V E) (d : ℕ) :
    G.maxDegree ≤ d ↔ ∀ x, G.degree x ≤ d := by
  rw [UGraph.maxDegree,maxValue,sup'_le_iff]
  simp

theorem cost (h : ∀ x, G.degree x ≤ k) : 2 * G.size ≤ G.order*k :=
  G.average_bounds.2.trans (Nat.mul_le_mul_left _ ((ports G k).mpr h))

theorem bound (h : ∀ x, G.degree x ≤ m) (t : G.diameter ≤ n) : G.order ≤ undirectedMoore m n := by
  apply (G.moore_bound t).trans
  have e := (ports G _).mpr h
  unfold undirectedMoore
  exact Nat.add_le_add_left (Nat.mul_le_mul e (sum_le_sum fun _ _ =>
    Nat.pow_le_pow_left (Nat.sub_le_sub_right e 1) _)) _

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem delay (G : UGraph V E) : G.diameter ≤ k ↔
    ∀ a b, ∃ p : G.Walk a b, p.Shortest ∧ p.length ≤ k := by
  rw [UGraph.diameter,Chain.diameter_le]
  constructor
  · intro h a b
    obtain ⟨p,c⟩ := Chain.shortest_exists (R := G.step) (ends := G.ends) (fun _ _ _ i => i)
      (ne_top_of_le_ne_top (ENat.coe_ne_top _) (h a b))
    exact ⟨p,c,ENat.coe_le_coe.mp (c.2.le.trans (h a b))⟩
  intro h a b
  obtain ⟨p,_,l⟩ := h a b
  exact Chain.distance_le_iff.mpr ⟨p,l⟩

omit [Fintype E] [DecidableEq V] in
theorem next (h : G.Connected) (d : x ≠ y) :
    ∃ z, G.Adj x z ∧ G.distance x y = G.distance z y + 1 ∧ G.distance z y < G.distance x y := by
  have r : G.distance x y ≠ ⊤ :=
    ne_top_of_le_ne_top (G.diameter_finite.mpr h) (Chain.distance_le_diameter G.step x y)
  obtain ⟨p,c⟩ := Chain.shortest_exists (R := G.step) (ends := G.ends) (fun _ _ _ t => t) r
  cases p with
  | nil => exact (d rfl).elim
  | @cons x z y e a p =>
    have l : G.distance x y = p.length + (1 : ℕ∞) := by
      rw [← show (↑(p.length+1) : ℕ∞) = G.distance x y from c.2]
      simp
    have t : G.distance x z ≤ 1 := Chain.distance_one.mpr (.inr ⟨e,a⟩)
    have b : G.distance x y ≤ G.distance z y + 1 :=
      (Chain.triangle G.step x z y).trans ((add_le_add_left t _).trans_eq (add_comm _ _))
    refine ⟨z,⟨e,a⟩,le_antisymm b ?_,?_⟩
    · rw [l]
      exact add_le_add_left p.distance_le _
    rw [l]
    exact p.distance_le.trans_lt (by exact_mod_cast Nat.lt_succ_self _)

omit [Fintype E] [DecidableEq V] in
theorem route (h : G.Connected) :
    ∃ r : V → V → V, (∀ x, r x x = x) ∧ ∀ x y, x ≠ y →
      G.Adj x (r x y) ∧ G.distance x y = G.distance (r x y) y + 1 ∧
      G.distance (r x y) y < G.distance x y := by
  have a (x y : V) : ∃ z, (x=y → z=x) ∧ (x≠y → G.Adj x z ∧
      G.distance x y = G.distance z y + 1 ∧ G.distance z y < G.distance x y) := by
    by_cases d : x=y
    · exact ⟨x,fun _ => rfl,fun g => (g d).elim⟩
    obtain ⟨z,j⟩ := next h d
    exact ⟨z,fun g => (d g).elim,fun _ => j⟩
  choose r f using a
  exact ⟨r,fun x => (f x x).1 rfl,fun x y => (f x y).2⟩

theorem loss [Nontrivial V] (s : G.Simple) :
    ∃ x y, x ≠ y ∧ ∃ B : Finset E, #B = G.minDegree ∧
      ∀ p : G.Walk x y, ¬Survives ∅ B p := by
  obtain ⟨x,_,a⟩ := exists_mem_eq_inf' univ_nonempty G.degree
  obtain ⟨y,d⟩ := exists_ne x
  refine ⟨x,y,d.symm,G.incidentEdges x,(G.incident_card s.1 x).trans a.symm,?_⟩
  rintro p h
  cases p with
  | nil => exact d rfl
  | @cons x z y e k p =>
    apply h.2 e List.mem_cons_self
    rw [UGraph.incidentEdges,mem_filter]
    exact ⟨mem_univ _,by rw [UGraph.Inc,show G.ends e = _ from k];simp⟩

end Boxes

end
end Xu
