import XuGraph.Chapter07.PointOrbits
import XuGraph.Chapter07.Symmetry
import XuGraph.Chapter04.Whitney
import XuGraph.Chapter01.Kings
import XuGraph.Chapter01.Converse
import XuGraph.Chapter01.ComponentCounts
import XuGraph.Chapter01.EulerCriteria

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

def countRow [Fintype V] (R : V → V → Prop) (x : V) := #{y | R x y}

theorem countRow_congr [Fintype V] [Fintype W] {R : V → V → Prop} {S : W → W → Prop}
    (f : V ≃ W) (h : ∀ i j, R i j ↔ S (f i) (f j)) (x : V) :
    countRow R x = countRow S (f x) := by
  unfold countRow
  apply card_bij' (fun y _ => f y) (fun y _ => f.symm y)
  · intro y hy
    exact mem_filter.mpr ⟨mem_univ _,(h x y).mp (mem_filter.mp hy).2⟩
  · intro y hy
    refine mem_filter.mpr ⟨mem_univ _,(h x _).mpr ?_⟩
    rw [f.apply_symm_apply]
    exact (mem_filter.mp hy).2
  · exact fun _ _ => f.symm_apply_apply _
  exact fun _ _ => f.apply_symm_apply _

theorem PointSimilar.count [Fintype V] {R : V → V → Prop} (h : PointSimilar R x y) :
    countRow R x = countRow R y := by
  obtain ⟨p,rfl⟩ := h
  exact countRow_congr p.val p.property x

namespace DGraph
variable {D : DGraph V E}

theorem similar_reverse : PointSimilar D.Arc x y ↔ PointSimilar D.reverse.Arc x y :=
  similar_congr D.reverse_group

theorem transit_reverse : D.VertexTransitive ↔ D.reverse.VertexTransitive :=
  transitive_congr D.reverse_group

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem out_eq_row (s : D.Simple) (x : V) : D.outDegree x = countRow D.Arc x :=
  D.out_card s x

theorem in_eq_row (s : D.Simple) (x : V) :
    D.inDegree x = countRow (fun u v => D.Arc v u) x := by
  rw [← (D.reverse_degrees x).1,out_eq_row (D.reverse_simple s)]
  have r : D.reverse.Arc = fun u v => D.Arc v u := by
    funext u v;apply propext;simp [Arc,reverse,Prod.ext_iff,and_comm]
  rw [r]

theorem similar_degrees (s : D.Simple) (h : PointSimilar D.Arc x y) :
    D.outDegree x = D.outDegree y ∧ D.inDegree x = D.inDegree y := by
  rw [out_eq_row s,out_eq_row s,← (D.reverse_degrees x).1,← (D.reverse_degrees y).1,
    out_eq_row (D.reverse_simple s),out_eq_row (D.reverse_simple s)]
  exact ⟨h.count,(similar_reverse.mp h).count⟩

theorem vertex_regular (s : D.Simple) (h : D.VertexTransitive) (x : V) :
    D.Regular (D.outDegree x) := by
  have o (v) := (similar_degrees s (h v x)).1
  have i (v) := (similar_degrees s (h v x)).2
  have a := D.degree_sums.1.trans D.degree_sums.2.symm
  simp only [o,i,sum_const,card_univ,smul_eq_mul] at a
  haveI := D.vertices
  have b := Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := V)) a
  exact fun v => ⟨o v,(i v).trans b.symm⟩

theorem vertex_balanced (s : D.Simple) (h : D.VertexTransitive) : D.Balanced :=
  fun x => (vertex_regular s h x x).2.symm

theorem vertex_euler (s : D.Simple) (h : D.VertexTransitive) (c : D.Connected) :
    D.Eulerian := D.euler_iff.mpr ⟨c,vertex_balanced s h⟩

theorem vertex_strong (s : D.Simple) (h : D.VertexTransitive) :
    D.Strong ↔ D.Connected := D.balanced_strong (vertex_balanced s h)

end DGraph

namespace UGraph

theorem transit_symmetric : G.VertexTransitive ↔ G.symmetric.VertexTransitive :=
  transitive_congr G.symmetric_group

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem degree_eq_row (s : G.Simple) (x : V) : G.degree x = countRow G.Adj x := by
  rw [← (G.symmetric_degrees x).1,DGraph.out_eq_row (G.symmetric_simple s)]
  rw [show G.symmetric.Arc = G.Adj from funext fun _ => funext fun _ => propext G.paired_arc]

theorem similar_degrees (s : G.Simple) (h : PointSimilar G.Adj x y) :
    G.degree x = G.degree y := by
  rw [degree_eq_row s,degree_eq_row s,h.count]

theorem vertex_regular (s : G.Simple) (h : G.VertexTransitive) (x : V) :
    G.Regular (G.degree x) := fun v => similar_degrees s (h v x)

end UGraph

end
end Xu
