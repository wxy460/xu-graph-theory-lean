import XuGraph.Chapter01.Cycles

namespace Xu
variable {V E : Type*} {x y : V} {n : ℕ}
namespace Chain
variable {R S : E → V → V → Prop}

def reverseInto (f : ∀ ⦃e a b⦄, R e a b → S e b a) :
    {x y : V} → Chain R x y → Chain S y x
  | _,_,.nil x => .nil x
  | _,_,.cons e h p => (p.reverseInto f).snoc e (f h)

variable (f : ∀ ⦃e a b⦄, R e a b → S e b a)

theorem reverseInto_vertices (p : Chain R x y) :
    (p.reverseInto f).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => rw [reverseInto,snoc_vertices,ih,vertices,List.reverse_cons]

theorem reverseInto_edges (p : Chain R x y) : (p.reverseInto f).edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp only [reverseInto,snoc,append_edges,ih,edges,List.reverse_cons]

theorem reverseInto_length (p : Chain R x y) : (p.reverseInto f).length = p.length := by
  rw [length,reverseInto_edges,List.length_reverse];rfl

theorem reverseInto_cycle (p : Chain R x x) (h : p.IsCycle) : (p.reverseInto f).IsCycle := by
  rw [IsCycle,reverseInto_length,reverseInto_vertices,List.tail_reverse,List.nodup_reverse,
    Trail,reverseInto_edges,List.nodup_reverse]
  refine ⟨h.1,?_,h.2.2⟩
  have nd := h.2.1
  rw [p.last_of_tail h.1] at nd
  rw [p.first_of_drop h.1,List.nodup_cons]
  exact ⟨fun m => nd.disjoint m List.mem_cons_self,(List.nodup_append.mp nd).1⟩

theorem CycleLength.reverse (h : CycleLength R n) (f : ∀ ⦃e a b⦄, R e a b → S e b a) :
    CycleLength S n := by
  obtain ⟨x,p,hp,eq⟩ := h
  exact ⟨x,p.reverseInto f,p.reverseInto_cycle f hp,(p.reverseInto_length f).trans eq⟩

theorem reverse_distance_le (f : ∀ ⦃e a b⦄, R e a b → S e b a) :
    distance S y x ≤ distance R x y := by
  apply le_iInf
  intro p
  simpa only [reverseInto_length] using (p.reverseInto f).distance_le

end Chain

namespace DGraph
variable (D : DGraph V E)

theorem reverse_step {a : E} : D.reverse.step a y x ↔ D.step a x y :=
  ⟨fun eq => Prod.swap_injective eq,fun eq => congrArg Prod.swap eq⟩

theorem reverse_cycle : Chain.CycleLength D.reverse.step n ↔ Chain.CycleLength D.step n :=
  ⟨fun h => h.reverse (fun _ _ _ r => D.reverse_step.mp r),
    fun h => h.reverse (fun _ _ _ r => D.reverse_step.mpr r)⟩

theorem reverse_acyclic : Chain.Acyclic D.reverse.step ↔ Chain.Acyclic D.step := by
  simp only [Chain.Acyclic,D.reverse_cycle]

theorem reverse_distance (x y : V) : D.reverse.distance x y = D.distance y x :=
  le_antisymm (Chain.reverse_distance_le (fun _ _ _ r => D.reverse_step.mpr r))
    (Chain.reverse_distance_le (fun _ _ _ r => D.reverse_step.mp r))

theorem reverse_simple (s : D.Simple) : D.reverse.Simple :=
  ⟨fun e eq => s.1 e (Eq.symm eq),fun _ _ eq => s.2 (Prod.swap_injective eq)⟩

theorem reverse_degrees [Fintype E] [DecidableEq V] (x : V) :
    D.reverse.outDegree x = D.inDegree x ∧ D.reverse.inDegree x = D.outDegree x :=
  ⟨rfl,rfl⟩

end DGraph
end Xu
