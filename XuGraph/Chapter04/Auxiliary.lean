import XuGraph.Chapter04.CheapestRoute
import XuGraph.Chapter02.DepthCycles

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E) {S : Finset E}

theorem restrict_directed (p : D.DirectedWalk x y) (s : ∀ e ∈ p.edges, e ∈ S) :
    ∃ q : (D.onEdges S).DirectedWalk x y, q.vertices = p.vertices ∧
      q.edges.map Subtype.val = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e h p ih =>
    obtain ⟨q,a,b⟩ := ih fun i k => s i (List.mem_cons_of_mem _ k)
    exact ⟨.cons ⟨e,s e List.mem_cons_self⟩ h q,congrArg (List.cons _) a,congrArg (List.cons _) b⟩

theorem negative_restricted (w : E → ℝ) (S : Finset E) :
    D.NegativeCycle (· ∈ S) w ↔
      (D.onEdges S).NegativeCycle (fun _ => True) (fun i => w i.val) := by
  constructor
  · rintro ⟨v,p,a,⟨_,n,t⟩,l⟩
    obtain ⟨q,u,d⟩ := D.restrict_directed (S := S) p a
    refine ⟨v,q,fun _ _ => trivial,⟨rfl,List.Nodup.of_map Subtype.val ?_,?_⟩,?_⟩
    · rw [d];exact n
    · rwa [Chain.interior,u]
    simpa only [Chain.pathWeight,← d,List.map_map] using l
  rintro ⟨v,p,_,⟨_,n,t⟩,l⟩
  obtain ⟨q,u,d⟩ := D.restrict_projection p
  refine ⟨v,q,?_,⟨rfl,?_,?_⟩,?_⟩
  · intro e m
    rw [d] at m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact i.property
  · rw [Chain.Trail,d]
    exact n.map Subtype.val_injective
  · rwa [Chain.interior,u]
  simpa only [Chain.pathWeight,d,List.map_map] using l

end DGraph

namespace CostNetwork
variable [Fintype E] (C : CostNetwork V E) {f : E → ℝ}

noncomputable def support (f : E → ℝ) := univ.filter (C.available f)

theorem mem_support {a : E × Bool} : a ∈ C.support f ↔ C.available f a := by simp [support]

noncomputable def auxWeight (f : E → ℝ) (e : C.support f) := C.rate e.val

theorem negative_auxiliary :
    C.Negative f ↔ (C.auxiliary f).NegativeCycle (fun _ => True) (C.auxWeight f) := by
  have r : C.available f = (· ∈ C.support f) := funext fun _ => propext C.mem_support.symm
  conv_lhs => rw [Negative,r]
  exact C.net.graph.paired.negative_restricted C.rate (C.support f)

theorem profitable_auxiliary :
    C.Profitable f ↔ (C.auxiliary f).NegativeCycle (fun _ => True) (C.auxWeight f) :=
  C.profitable_iff.trans C.negative_auxiliary

theorem auxiliary_walk {p : C.walk x y} (a : C.net.graph.paired.Allowed (C.available f) p) :
    ∃ q : (C.auxiliary f).DirectedWalk x y, q.vertices = p.vertices ∧
      q.edges.map Subtype.val = p.edges ∧ q.pathWeight (C.auxWeight f) = C.charge p := by
  obtain ⟨q,t,u⟩ := C.net.graph.paired.restrict_directed (S := C.support f) p
    (fun i b => C.mem_support.mpr (a i b))
  refine ⟨q,t,u,?_⟩
  rw [charge,Chain.pathWeight,Chain.pathWeight,← u,List.map_map]
  rfl

theorem auxiliary_project (q : (C.auxiliary f).DirectedWalk x y) :
    ∃ p : C.walk x y, C.net.graph.paired.Allowed (C.available f) p ∧ q.vertices = p.vertices ∧
      q.edges.map Subtype.val = p.edges ∧ q.pathWeight (C.auxWeight f) = C.charge p := by
  obtain ⟨p,t,u⟩ := C.net.graph.paired.restrict_projection (F := C.support f) q
  refine ⟨p,?_,t.symm,u.symm,?_⟩
  · intro i b
    rw [u] at b
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    exact C.mem_support.mp j.property
  rw [charge,Chain.pathWeight,Chain.pathWeight,u,List.map_map]
  rfl

theorem shortest_auxiliary {p : C.net.Route} :
    C.Shortest f p ↔ ∃ q : (C.auxiliary f).DirectedWalk C.net.source C.net.sink,
      q.edges.map Subtype.val = p.edges ∧
      ∀ r : (C.auxiliary f).DirectedWalk C.net.source C.net.sink,
        q.pathWeight (C.auxWeight f) ≤ r.pathWeight (C.auxWeight f) := by
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨q,_,t,l⟩ := C.auxiliary_walk a
    refine ⟨q,t,fun r => ?_⟩
    obtain ⟨s,u,_,_,d⟩ := C.auxiliary_project r
    rw [l,d]
    exact m s u
  rintro ⟨q,t,l⟩
  refine ⟨?_,fun r a => ?_⟩
  · intro i b
    rw [← t] at b
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
    exact C.mem_support.mp j.property
  obtain ⟨s,_,_,d⟩ := C.auxiliary_walk a
  rw [← d,charge,Chain.pathWeight,← t,List.map_map]
  exact l s

end CostNetwork
end Xu
