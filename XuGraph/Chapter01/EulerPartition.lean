import XuGraph.Chapter01.EulerCriteria

namespace Xu
variable {V E : Type*} {R : E → V → V → Prop}
namespace Chain

def CyclePartition (R : E → V → V → Prop) : Prop :=
  ∃ L : List (LoopPart R), (∀ c ∈ L, c.walk.IsCycle) ∧
    (L.flatMap LoopPart.edges).Nodup ∧ ∀ e, e ∈ L.flatMap LoopPart.edges

theorem Eulerian.partition (h : Eulerian R) : CyclePartition R := by
  obtain ⟨x,p,tr,all,_⟩ := h
  obtain ⟨L,red,perm⟩ := p.decompose
  have nodup := perm.nodup_iff.mp tr
  have single := (List.nodup_flatMap.mp nodup).1
  exact ⟨L,fun c m => ⟨(red c m).1,(red c m).2,single c m⟩,
    nodup,fun e => perm.mem_iff.mp (all e)⟩

theorem partition_sum [Fintype E] (L : List (LoopPart R))
    (tr : (L.flatMap LoopPart.edges).Nodup) (all : ∀ e, e ∈ L.flatMap LoopPart.edges)
    (f : E → ℕ) : ∑ e, f e = (L.map fun c => c.walk.edgeSum f).sum := by
  classical
  have eq : (L.flatMap LoopPart.edges).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun e => List.mem_toFinset.mpr (all e)
  rw [← eq,List.sum_toFinset _ tr]
  clear eq tr all
  induction L with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons]
    rfl

end Chain

variable [Fintype E] [DecidableEq V]

theorem DGraph.partition_balanced (D : DGraph V E) (h : Chain.CyclePartition D.step) : D.Balanced := by
  obtain ⟨L,_,nd,all⟩ := h
  intro v
  rw [DGraph.BalancedAt,DGraph.outDegree,DGraph.inDegree,
    Chain.partition_sum L nd all,Chain.partition_sum L nd all]
  have eq (c : Chain.LoopPart D.step) := Nat.add_right_cancel (D.trail_balance c.walk v)
  exact congrArg List.sum (List.map_congr_left fun c _ => eq c)

theorem UGraph.partition_even (G : UGraph V E) (h : Chain.CyclePartition G.step) : G.EvenGraph := by
  obtain ⟨L,cycles,nd,all⟩ := h
  intro v
  rw [UGraph.degree,Chain.partition_sum L nd all]
  clear nd all cycles
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons c cs ih =>
    rw [List.map_cons,List.sum_cons]
    exact ((G.walk_parity c.walk v).mpr Iff.rfl).add ih

theorem DGraph.euler_partition_iff [Fintype V] (D : DGraph V E) :
    D.Eulerian ↔ D.Connected ∧ Chain.CyclePartition D.step :=
  ⟨fun h => ⟨(D.euler_iff.mp h).1,h.partition⟩,
    fun h => D.euler_iff.mpr ⟨h.1,D.partition_balanced h.2⟩⟩

theorem UGraph.euler_partition_iff (G : UGraph V E) :
    G.Eulerian ↔ G.Connected ∧ Chain.CyclePartition G.step :=
  ⟨fun h => ⟨(G.euler_iff.mp h).1,h.partition⟩,
    fun h => G.euler_iff.mpr ⟨h.1,G.partition_even h.2⟩⟩

end Xu
