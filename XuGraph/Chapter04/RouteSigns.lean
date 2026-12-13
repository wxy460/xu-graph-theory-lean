import XuGraph.Chapter04.MaxFlow

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E)

def SignedPath (p : D.paired.DirectedWalk x y) :=
  (p.edges.map Prod.fst).Nodup ∧ p.interior.Nodup

theorem lift_signed (p : D.Walk x y) :
    ∃ q : D.paired.DirectedWalk x y, q.vertices = p.vertices ∧
      q.edges.map Prod.fst = p.edges ∧ (D.SignedPath q ↔ p.Path) := by
  suffices ∃ q : D.paired.DirectedWalk x y, q.vertices = p.vertices ∧ q.edges.map Prod.fst = p.edges by
    obtain ⟨q,t,u⟩ := this
    exact ⟨q,t,u,by rw [SignedPath,Chain.Path,Chain.Trail,Chain.interior,Chain.interior,t,u]⟩
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e a p ih =>
    obtain ⟨q,r,l⟩ := ih
    obtain ⟨b,s⟩ := D.paired_arc.mp a
    exact ⟨.cons (e,b) s q,congrArg (List.cons _) r,congrArg (List.cons _) l⟩

theorem forget_signs (p : D.paired.DirectedWalk x y) :
    ∃ q : D.Walk x y, q.vertices = p.vertices ∧
      q.edges = p.edges.map Prod.fst ∧ (q.Path ↔ D.SignedPath p) := by
  suffices ∃ q : D.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges.map Prod.fst by
    obtain ⟨q,t,u⟩ := this
    exact ⟨q,t,u,by rw [SignedPath,Chain.Path,Chain.Trail,Chain.interior,Chain.interior,t,u]⟩
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e a p ih =>
    obtain ⟨q,r,l⟩ := ih
    exact ⟨.cons e.1 (D.paired_arc.mpr ⟨e.2,a⟩) q,congrArg (List.cons _) r,congrArg (List.cons _) l⟩

theorem signed_simple (p : D.paired.DirectedWalk x y) (h : p.Simple) : D.SignedPath p :=
  ⟨D.paired_simple p h,(p.simple_path D.paired.compatible h).2⟩

theorem signed_once {p : D.paired.DirectedWalk x y} (a : D.SignedPath p) (e : E) :
    (e,false) ∈ p.edges → (e,true) ∉ p.edges := by
  intro l r
  exact Bool.false_ne_true (congrArg Prod.snd (List.inj_on_of_nodup_map a.1 l r rfl))

end DGraph

namespace CapacityNetwork
variable (N : CapacityNetwork V E) {f : E → ℝ}

def forward (p : N.graph.paired.DirectedWalk x y) : Set E := {e | (e,false) ∈ p.edges}
def backward (p : N.graph.paired.DirectedWalk x y) : Set E := {e | (e,true) ∈ p.edges}

theorem signs_disjoint {p : N.graph.paired.DirectedWalk x y} (a : N.graph.SignedPath p) :
    Disjoint (N.forward p) (N.backward p) :=
  Set.disjoint_left.mpr fun e => N.graph.signed_once a e

def Saturated (f : E → ℝ) (p : N.graph.paired.DirectedWalk x y) :=
  N.graph.SignedPath p ∧ ∃ e ∈ p.edges, N.residual f e = 0

def OpenRoute (f : E → ℝ) (p : N.graph.paired.DirectedWalk x y) :=
  N.graph.SignedPath p ∧ ∀ e ∈ p.edges, 0 < N.residual f e

theorem residual_nonneg (h : N.Bounded f) (e : E × Bool) : 0 ≤ N.residual f e := by
  rcases e with ⟨e,_|_⟩
  · exact sub_nonneg.mpr (h e).2
  exact (h e).1

theorem open_iff_not_saturated (h : N.Bounded f) {p : N.graph.paired.DirectedWalk x y}
    (a : N.graph.SignedPath p) : N.OpenRoute f p ↔ ¬N.Saturated f p := by
  refine ⟨fun t b => ?_,fun u => ⟨a,fun e i => ?_⟩⟩
  · obtain ⟨e,i,z⟩ := b.2
    exact (t.2 e i).ne' z
  exact lt_of_le_of_ne (N.residual_nonneg h e) (fun l => u ⟨a,e,i,l.symm⟩)

abbrev Route := N.graph.paired.DirectedWalk N.source N.sink
def Incrementing (f : E → ℝ) (p : N.Route) := N.OpenRoute f p

theorem incrementing_iff (p : N.Route) :
    N.Incrementing f p ↔ N.graph.SignedPath p ∧ 0 < N.bottleneck f p := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨e,i,l⟩ := N.bottleneck_attained f p
    exact ⟨a,l ▸ b e i⟩
  rintro ⟨a,b⟩
  exact ⟨a,fun e i => lt_of_lt_of_le b (N.bottleneck_le f p e i)⟩

theorem saturated_iff (h : N.Bounded f) {p : N.Route} (a : N.graph.SignedPath p) :
    N.Saturated f p ↔ N.bottleneck f p = 0 := by
  have u := N.open_iff_not_saturated h a
  change N.Incrementing f p ↔ _ at u
  rw [N.incrementing_iff,and_iff_right a] at u
  obtain ⟨e,_,l⟩ := N.bottleneck_attained f p
  have r := N.residual_nonneg h e
  rw [l] at r
  exact ⟨fun w => le_antisymm (le_of_not_gt fun q => u.mp q w) r,
    fun w => by_contra fun q => (u.mpr q).ne' w⟩

theorem exists_incrementing :
    (∃ p, N.Incrementing f p) ↔ N.Augmentable f := by
  constructor
  · rintro ⟨p,_,b⟩
    exact (N.reaches_sink f).mp ((N.graph.paired.via_walk _).mpr ⟨p,b⟩)
  rintro ⟨p,a,b⟩
  exact ⟨p,N.graph.signed_simple p a,b⟩

theorem revised_formula (f : E → ℝ) (p : N.Route) (a : N.graph.SignedPath p) (e : E) :
    N.augment f p e =
      if e ∈ N.forward p then f e + N.bottleneck f p
      else if e ∈ N.backward p then f e - N.bottleneck f p else f e := by
  have l := N.graph.signed_once a e
  by_cases i : (e,false) ∈ p.edges
  · simp [augment,adjust,forward,i,l i]
  by_cases j : (e,true) ∈ p.edges <;> simp [augment,adjust,forward,backward,i,j]

variable [Fintype E] [DecidableEq V]

theorem revised (h : N.Flow f) {p : N.Route} (a : N.Incrementing f p) :
    N.Flow (N.augment f p) ∧ N.value (N.augment f p) = N.value f + N.bottleneck f p ∧
      N.value f < N.value (N.augment f p) := by
  have t := ((N.incrementing_iff p).mp a).2
  obtain ⟨r,l⟩ := N.augmentation h (List.Nodup.of_map Prod.fst a.1.1 : p.Trail)
    t.le (N.bottleneck_le f p)
  exact ⟨r,l,lt_of_lt_of_eq (lt_add_of_pos_right _ t) l.symm⟩

theorem ford_fulkerson [Fintype V] (h : N.Flow f) :
    N.Maximum f ↔ ¬∃ p, N.Incrementing f p := by
  rw [N.exists_incrementing,N.maximum_iff h]

end CapacityNetwork
end Xu
