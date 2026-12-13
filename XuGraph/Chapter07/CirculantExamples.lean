import XuGraph.Chapter07.CirculantGCD
import XuGraph.Chapter03.Wheels
import XuGraph.Chapter07.EdgeOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Circulant
variable [NeZero n] {S : Finset (Fin n)}

def half (n : ℕ) [NeZero n] := (univ : Finset (Fin n)).filter fun x => 0 < x.val ∧ x.val ≤ n / 2

theorem half_zero (n : ℕ) [NeZero n] : 0 ∉ half n := by simp [half]

theorem complete_graph (n : ℕ) [NeZero n] : (undirected (half n) (half_zero n)).Complete := by
  refine ⟨simple_graph _,fun i j e => ?_⟩
  rw [adj,← neg_sub j i]
  have t : j-i ≠ 0 := sub_ne_zero.mpr e.symm
  have l := (j-i).isLt
  have p : 0 < (j-i).val := Nat.pos_of_ne_zero fun q => t (Fin.ext q)
  simp only [half,mem_filter,mem_univ,true_and,Fin.val_neg,if_neg t]
  omega

omit [NeZero n] in
theorem unit_digraph (n : ℕ) :
    (directed ({1} : Finset (Fin (n+2)))).Isomorphic (DGraph.cycleGraph (n+1)) := by
  refine (DGraph.iso_iff (simple (by simp)).2 (fun _ _ e => congrArg Prod.fst e)).mpr ?_
  exact ⟨Equiv.refl _,unit_arc⟩

omit [NeZero n] in
theorem unit_graph (n : ℕ) :
    (undirected ({1} : Finset (Fin (n+3))) (by simp)).Isomorphic (UGraph.cycleGraph (n+2)) :=
  (UGraph.iso_iff (simple_graph _).2 (UGraph.Wheel.simple_rim n).2).mpr
    ⟨Equiv.refl _,unit_adj⟩

theorem doubled_pair : (undirected ({1} : Finset (Fin 2)) (by decide)).Complete ∧
    ¬(undirected ({1} : Finset (Fin 2)) (by decide)).Isomorphic (UGraph.cycleGraph 1) := by
  refine ⟨⟨simple_graph _,fun i j n => (adj _ i j).mpr ?_⟩,?_⟩
  · revert i j;decide
  rintro ⟨p⟩
  obtain ⟨a,e⟩ := p.edge.surjective 0
  obtain ⟨b,f⟩ := p.edge.surjective 1
  have g : (UGraph.cycleGraph 1).ends (p.edge a) = (UGraph.cycleGraph 1).ends (p.edge b) := by
    rw [e,f];decide
  rw [p.map_ends,p.map_ends] at g
  have z := (simple_graph (by decide : 0 ∉ ({1} : Finset (Fin 2)))).2
    (Sym2.map.injective p.vertex.injective g)
  rw [z,f] at e
  exact (by decide : (1 : Fin 2) ≠ 0) e

def printed (S : Finset (Fin n)) (x y : Fin n) :=
  ∃ s ∈ S, Nat.dist x.val y.val ≡ s.val [MOD n]

theorem printed_three :
    (∀ i j : Fin 3, printed {1} i j ↔ Nat.dist i.val j.val = 1) ∧
    ¬PointTransitive (printed ({1} : Finset (Fin 3))) := by
  have e : ∀ i j : Fin 3, printed {1} i j ↔ Nat.dist i.val j.val = 1 := by
    unfold printed
    decide +kernel
  refine ⟨e,fun t => ?_⟩
  obtain ⟨p,h⟩ := t 1 0
  have g (u : Fin 3) (s : Nat.dist 1 u.val = 1) : p.val u = 1 := by
    have m := (e _ _).mp ((p.property 1 u).mp ((e 1 u).mpr s))
    rw [h] at m
    simpa [Fin.ext_iff,Nat.dist] using m
  exact (by decide : (0 : Fin 3) ≠ 2) (p.val.injective ((g 0 (by decide)).trans
    (g 2 (by decide)).symm))

def steps (S : Finset (Fin n)) : Finset (Fin n) := S ∪ S.image Neg.neg

theorem graph_arcs (h : 0 ∉ S) (u v : Fin n) :
    (undirected S h).Adj u v ↔ (directed (steps S)).Arc u v := by
  rw [adj,arc]
  simp [steps,neg_eq_iff_eq_neg]

theorem graph_regular (h : 0 ∉ S) [Fintype (graph S h).edgeSet] :
    (undirected S h).Regular (steps S).card := by
  have o : 0 ∉ steps S := by simp [steps,h]
  have e : (undirected S h).Adj = (directed (steps S)).Arc :=
    funext fun _ => funext fun _ => propext (graph_arcs h _ _)
  intro x
  rw [UGraph.degree_eq_row (simple_graph h),e,← DGraph.out_eq_row (simple o)]
  exact (regular o x).1

theorem figure75 :
    ∀ S : Finset (Fin 8), S = {1,2} ∨ S = {1,5} →
      (directed S).Simple ∧ (directed S).VertexTransitive ∧
      (directed S).Regular 2 ∧ (directed S).Strong := by
  intro S c
  have z : 0 ∉ S := by rcases c with (rfl|rfl) <;> decide
  have r := regular z
  rw [show S.card = 2 from by rcases c with (rfl|rfl) <;> decide] at r
  exact ⟨simple z,transitive _,r,(strong_iff_gcd _).mpr (by rcases c with (rfl|rfl) <;> decide)⟩

theorem figure76 :
    ∀ (S : Finset (Fin 8)) (h : 0 ∉ S), S = {1,4} ∨ S = {1,3} →
      (undirected S h).VertexTransitive ∧
        (steps S).card = (if S = {1,4} then 3 else 4) := by
  rintro _ h (rfl|rfl) <;> exact ⟨graph_transitive h,by decide⟩

end Circulant

end
end Xu
