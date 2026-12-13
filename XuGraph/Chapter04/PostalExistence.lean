import XuGraph.Chapter04.PostalRoutes

namespace Xu
open Finset
variable {V E : Type*} {x y : V}
namespace DGraph
variable (D : DGraph V E)

theorem covers_postal (c : D.Connected) (p : D.DirectedWalk x x)
    (all : ∀ i, i ∈ p.edges) : p.Postal := by
  refine ⟨all,fun v => ?_⟩
  have t := c x v
  induction t with
  | refl => exact p.start_mem
  | tail _ a _ =>
    rcases a with (⟨e,h⟩|⟨e,h⟩) <;> exact p.vertex_of_edge D.compatible (all e)
      (by rw [D.compatible h];simp)

theorem post_strong (h : Chain.HasPost D.step) : D.Strong := by
  obtain ⟨x,p,_,v⟩ := h
  intro u w
  obtain ⟨_,a,_⟩ := p.split_vertex (v u)
  obtain ⟨b,_,_⟩ := p.split_vertex (v w)
  exact (a.append b).reach

theorem post_through (h : D.Strong) (x : V) (F : Finset E) :
    ∃ p : D.DirectedWalk x x, ∀ i ∈ F, i ∈ p.edges := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨.nil _,by simp⟩
  | @insert e F _ ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q⟩ := Chain.of_reach (R := D.step) (h x (D.tail e))
    obtain ⟨z⟩ := Chain.of_reach (R := D.step) (h (D.head e) x)
    refine ⟨p.append (q.append (.cons e rfl z)),?_⟩
    intro i m
    rw [Chain.append_edges,Chain.append_edges,Chain.edges]
    rcases mem_insert.mp m with rfl|mi
    · simp
    exact List.mem_append_left _ (hp _ mi)

theorem post_iff_strong [Fintype E] : Chain.HasPost D.step ↔ D.Strong := by
  refine ⟨D.post_strong,fun h => ?_⟩
  obtain ⟨x⟩ := D.vertices
  obtain ⟨p,b⟩ := D.post_through h x univ
  have c : D.Connected := fun u v =>
    Relation.ReflTransGen.mono (r := D.Arc) (p := D.Adj) (fun _ _ a => Or.inl a) (h u v)
  exact ⟨x,p,D.covers_postal c p fun i => b i (mem_univ _)⟩

def postalCopies (n : E → ℕ) : DGraph V (Σ i, Fin (n i + 1)) :=
  ⟨D.vertices,fun a => D.ends a.1⟩

theorem connected_duplicate (c : D.Connected) (n : E → ℕ) : (D.postalCopies n).Connected := by
  intro a b
  apply Relation.ReflTransGen.mono _ (c a b)
  rintro u v (⟨e,t⟩|⟨e,t⟩)
  · exact .inl ⟨⟨e,0⟩,t⟩
  exact .inr ⟨⟨e,0⟩,t⟩

variable [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]

theorem balanced_post (p : D.DirectedWalk x x) (h : p.Postal) :
    (D.postalCopies p.repeats).Balanced := by
  obtain ⟨q,⟨_,e⟩,_⟩ := h.lift
  exact ((D.postalCopies p.repeats).euler_iff.mp ⟨x,q,e⟩).2

theorem post_of_balanced (c : D.Connected) (n : E → ℕ) (b : (D.postalCopies n).Balanced) (r : V) :
    ∃ p : D.DirectedWalk r r, p.Postal ∧ p.repeats = n := by
  obtain ⟨q,e⟩ := ((D.postalCopies n).euler_iff.mpr
    ⟨D.connected_duplicate c n,b⟩).at_vertex r
  exact ⟨_,Chain.projections (R := D.step) (n := n) q e⟩

def LightestCopies (w : E → ℝ) (n : E → ℕ) :=
  (D.postalCopies n).Balanced ∧ ∀ m, (D.postalCopies m).Balanced →
    ∑ e, (n e : ℝ) * w e ≤ ∑ e, (m e : ℝ) * w e

theorem duplicate_criterion (c : D.Connected) (w : E → ℝ) (p : D.DirectedWalk x x)
    (h : p.Postal) : p.OptimalPost w ↔ D.LightestCopies w p.repeats := by
  constructor
  · intro a
    refine ⟨D.balanced_post p h,fun m b => ?_⟩
    obtain ⟨q,k,t⟩ := D.post_of_balanced c m b x
    have le := a.2 q k
    rw [p.weight_decomposition h,q.weight_decomposition k,t] at le
    exact le_of_add_le_add_left le
  intro a
  refine ⟨h,fun _ q b => ?_⟩
  rw [p.weight_decomposition h,q.weight_decomposition b]
  exact add_le_add_right (a.2 _ (D.balanced_post q b)) _

end DGraph

namespace Figure422

def D : DGraph (Fin 6) (Fin 9) := ⟨inferInstance,
  fun i => #v[(0,1),(1,2),(2,0),(3,5),(5,4),(4,3),(0,3),(1,4),(2,5)][i]⟩

theorem blocked : ∀ y x, 3 ≤ y.val → x.val < 3 → ¬D.Reaches y x := by
  have closed : ∀ i, 3 ≤ (D.tail i).val → 3 ≤ (D.head i).val := by decide
  intro y x sy sx h
  obtain ⟨e,s,t⟩ := (D.reach_iff_cut y x).mp h {z | 3 ≤ z.val} sy (Nat.not_le_of_gt sx)
  exact t (closed e s)

theorem no_post : ¬Chain.HasPost D.step :=
  fun h => blocked 3 0 (by decide) (by decide) (D.post_strong h 3 0)

end Figure422
end Xu
