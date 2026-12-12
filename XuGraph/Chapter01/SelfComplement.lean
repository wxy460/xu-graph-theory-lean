import XuGraph.Chapter01.Relations
import XuGraph.Chapter01.Degrees
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.IntervalCases

namespace Xu
open Finset
variable {V E : Type*}

def LooplessRel.SelfComplementary (R : LooplessRel V) := R.Isomorphic R.complement

def DGraph.asRelation (D : DGraph V E) (h : D.Simple) : LooplessRel V where
  adj := D.Arc
  irrefl := by
    rintro x ⟨e, he⟩
    exact h.1 e (by simp [Loop, tail, head, he])

def simpleRelation (G : SimpleGraph V) : LooplessRel V :=
  ⟨G.Adj, fun x => G.loopless.irrefl x⟩

variable [Fintype V]

noncomputable def arcCount (R : LooplessRel V) : ℕ := by
  classical
  exact #{p : V × V | R.adj p.1 p.2}

theorem LooplessRel.self_count (R : LooplessRel V) (h : R.SelfComplementary) :
    2 * arcCount R = Fintype.card V * (Fintype.card V - 1) := by
  classical
  obtain ⟨p, hp⟩ := h
  have same : arcCount R = arcCount R.complement := by
    apply card_equiv (Equiv.prodCongr p p)
    intro x
    simp only [mem_filter, mem_univ, true_and]
    exact hp x.1 x.2
  let A := univ.filter (fun v : V × V => R.adj v.1 v.2)
  have sub : A ⊆ (univ : Finset V).offDiag := by
    rintro ⟨x, y⟩ ha
    obtain ⟨_, adj⟩ := mem_filter.mp ha
    exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, fun e => R.irrefl x (by change x = y at e; subst y; exact adj)⟩
  have other : arcCount R.complement = #((univ : Finset V).offDiag \ A) := by
    unfold arcCount
    apply congrArg Finset.card
    ext x
    simp [A, LooplessRel.complement]
  rw [two_mul]
  change #A + #A = _
  have both : #A + #((univ : Finset V).offDiag \ A) = #((univ : Finset V).offDiag) := by
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  rw [← other, ← same, offDiag_card, card_univ] at both
  rw [Nat.mul_sub, Nat.mul_one]
  exact both

theorem DGraph.self_count [Fintype E] (D : DGraph V E) (h : D.Simple)
    (hc : (D.asRelation h).SelfComplementary) : 2 * D.size = D.order * (D.order - 1) := by
  classical
  have eq : arcCount (D.asRelation h) = D.size := by
    unfold arcCount
    have edges : univ.filter (fun v : V × V => (D.asRelation h).adj v.1 v.2) =
        univ.image D.ends := by
      ext x
      simp [asRelation, Arc]
    rw [edges, card_image_of_injective _ h.2, card_univ]
    rfl
  rw [← eq]
  exact (D.asRelation h).self_count hc

theorem undirected_arcs (G : SimpleGraph V) [DecidableRel G.Adj] :
    arcCount (simpleRelation G) = 2 * #G.edgeFinset := by
  classical
  rw [← G.sum_degrees_eq_twice_card_edges, arcCount, card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]
  apply sum_congr rfl
  intro y _
  by_cases a : G.Adj x y <;> simp [simpleRelation, a]

theorem four_divides_order {n m : ℕ} (h : 4 * m = n * (n - 1)) :
    n % 4 = 0 ∨ n % 4 = 1 := by
  have eq := congrArg (fun t => t % 4) h
  change 4 * m % 4 = n * (n - 1) % 4 at eq
  rw [Nat.mul_mod n, Nat.mul_mod_right] at eq
  have a : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases h1 : n % 4
  · exact .inl rfl
  · exact .inr rfl
  · rw [show (n-1)%4 = 1 by omega] at eq; contradiction
  · rw [show (n-1)%4 = 2 by omega] at eq; contradiction

theorem self_complementary (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : (simpleRelation G).SelfComplementary) :
    4 * #G.edgeFinset = Fintype.card V * (Fintype.card V - 1) ∧
    (Fintype.card V % 4 = 0 ∨ Fintype.card V % 4 = 1) := by
  have eq := (simpleRelation G).self_count h
  rw [undirected_arcs, ← mul_assoc] at eq
  exact ⟨eq, four_divides_order eq⟩

end Xu
