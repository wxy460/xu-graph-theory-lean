import XuGraph.Chapter01.PathSplit
import XuGraph.Chapter02.DirectedGrowth

namespace Xu
open Finset
variable {V E W : Type*} [AddCommMonoid W] {x y z : V} {R : E → V → V → Prop}

namespace Chain

def pathWeight (p : Chain R x y) (w : E → W) : W := (p.edges.map w).sum

theorem weight_snoc (p : Chain R x y) (e : E) (a : R e y z) (w : E → W) :
    (p.snoc e a).pathWeight w = p.pathWeight w + w e := by
  simp [snoc,pathWeight,append_edges,edges]

theorem weight_cons (p : Chain R y z) (e : E) (a : R e x y) (w : E → W) :
    (p.cons e a).pathWeight w = w e + p.pathWeight w := by
  simp [pathWeight,edges]

variable [LinearOrder W] [IsOrderedCancelAddMonoid W]

theorem weight_nonneg (p : Chain R x y) {w : E → W} (pos : ∀ e, 0 ≤ w e) :
    0 ≤ p.pathWeight w := by
  induction p with
  | nil => simp [pathWeight,edges]
  | cons e a p ih => rw [weight_cons]; exact add_nonneg (pos e) ih

def WeightedShortest (p : Chain R x y) (w : E → W) :=
  p.Path ∧ ∀ q : Chain R x y, p.pathWeight w ≤ q.pathWeight w

end Chain

namespace DGraph
variable [LinearOrder W] (D : DGraph V E) (w : E → W) {r : V}

def HasDistance (x y : V) (d : W) :=
  ∃ p : D.DirectedWalk x y, p.WeightedShortest w ∧ p.pathWeight w = d

def ShortestOutTree (r : V) (F : Finset E) (d : V → W) :=
  D.SpanningOutTree r F ∧ ∀ y, ∃ p : D.DirectedWalk r y, p.WeightedShortest w ∧
    (∀ a ∈ p.edges, a ∈ F) ∧ p.pathWeight w = d y

def ShortestInTree (r : V) (F : Finset E) (d : V → W) :=
  D.SpanningInTree r F ∧ ∀ y, ∃ p : D.DirectedWalk y r, p.WeightedShortest w ∧
    (∀ a ∈ p.edges, a ∈ F) ∧ p.pathWeight w = d y

theorem has_distance_unique {a b : W} (h : D.HasDistance w x y a) (k : D.HasDistance w x y b) :
    a = b := by
  obtain ⟨p,⟨_,l⟩,rfl⟩ := h
  obtain ⟨q,⟨_,m⟩,rfl⟩ := k
  exact (l q).antisymm (m p)

theorem distances_of_tree {F : Finset E} {d : V → W} (h : D.ShortestOutTree w r F d) (v : V) :
    D.HasDistance w r v (d v) := by
  obtain ⟨p,u,_,e⟩ := h.2 v
  exact ⟨p,u,e⟩

theorem step_bound {d : V → W} (hx : D.HasDistance w r x (d x))
    (hy : D.HasDistance w r y (d y)) {a : E} (e : D.ends a = (x,y)) :
    d y ≤ d x + w a := by
  obtain ⟨p,_,s⟩ := hx
  obtain ⟨q,⟨_,m⟩,t⟩ := hy
  rw [← t,← s,← Chain.weight_snoc p a e]
  exact m _

theorem first_exit_bound [IsOrderedCancelAddMonoid W] {S : Set V} {d : V → W} (pos : ∀ e, 0 ≤ w e)
    (dist : ∀ v ∈ S, D.HasDistance w r v (d v)) {b : W}
    (cut : ∀ e, D.Leaves S e → b ≤ d (D.tail e) + w e)
    (p : D.DirectedWalk x y) (hx : x ∈ S) (hy : y ∉ S) :
    b ≤ d x + p.pathWeight w := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons u v z a e p ih =>
    rw [Chain.weight_cons,← add_assoc]
    by_cases hv : v ∈ S
    · exact (ih hv hy).trans (add_le_add_left (D.step_bound w (dist _ hx) (dist _ hv) e) _)
    have h := cut a (by simp [Leaves,tail,head,e,hx,hv])
    rw [tail,e] at h
    exact h.trans (le_add_of_nonneg_right (p.weight_nonneg pos))

end DGraph
end Xu
