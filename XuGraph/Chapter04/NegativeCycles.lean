import XuGraph.Chapter04.CostNetwork

namespace Xu
variable {V E : Type*} {x y : V}

namespace DGraph
variable (D : DGraph V E)

theorem return_on_same_edge {i : E × Bool} (a : D.paired.ends i = (x,y))
    (p : D.paired.DirectedWalk y x) (s : p.Simple) (t : i.1 ∈ p.edges.map Prod.fst) :
    p.edges = [(i.1,!i.2)] := by
  cases p with
  | nil => simp [Chain.edges] at t
  | @cons y z x j h q =>
    obtain ⟨b,d⟩ := List.nodup_cons.mp s
    have r : i.1 = j.1 := by
      rcases List.mem_cons.mp t with l|l
      · exact l
      obtain ⟨e,g,v⟩ := List.mem_map.mp l
      exact (b (q.vertex_of_edge D.paired.compatible g (by
        rw [paired_underlying,v,← D.paired_underlying,D.paired.compatible a]
        simp))).elim
    have ne : j ≠ i := by
      intro e
      rw [e,a] at h
      have k := (Prod.mk.inj h).1
      exact b (k ▸ q.end_mem)
    have op : j = (i.1,!i.2) := by
      refine Prod.ext r.symm ?_
      have l : j.2 ≠ i.2 := fun g => ne (Prod.ext r.symm g)
      cases e : j.2 <;> cases u : i.2 <;> simp_all
    have rev : D.paired.ends (i.1,!i.2) = (D.paired.ends i).swap := by
      rcases i with ⟨e,_|_⟩ <;> rfl
    rw [op,rev,a] at h
    have j' : x = z := (Prod.mk.inj h).2
    subst z
    rw [Chain.edges,op]
    cases q with
    | nil => rfl
    | cons _ _ r => exact ((List.nodup_cons.mp d).1 r.end_mem).elim

end DGraph

namespace CostNetwork
variable (C : CostNetwork V E) {f : E → ℝ}

theorem negative_projects {p : C.walk x x} (n : p.vertices.tail.Nodup) (a : C.charge p < 0) :
    0 < p.length ∧ C.net.graph.SignedPath p := by
  refine ⟨?_,?_,(List.dropLast_sublist _).nodup n⟩
  · cases p with
    | nil => simp [charge,Chain.pathWeight,Chain.edges] at a
    | cons _ _ _ => exact Nat.succ_pos _
  cases p with
  | nil => exact List.nodup_nil
  | cons i h q =>
    have s : q.Simple := n
    refine List.nodup_cons.mpr ⟨fun t => ?_,C.net.graph.paired_simple q s⟩
    have u := C.net.graph.return_on_same_edge h q s t
    unfold charge Chain.pathWeight at a
    rw [Chain.edges,u] at a
    cases i with
    | mk e b => cases b <;> simp [rate] at a

theorem profitable_iff [Fintype E] : C.Profitable f ↔ C.Negative f := by
  constructor
  · rintro ⟨x,p,⟨_,t,a⟩,b⟩
    exact ⟨x,p,a,⟨rfl,List.Nodup.of_map _ t.1,t.2⟩,b⟩
  contrapose!
  intro h
  apply (C.net.graph.paired.conservative_iff (C.available f) C.rate).mp
  intro x p g n
  by_contra! l
  obtain ⟨v,r⟩ := C.negative_projects n l
  exact h ⟨x,p,⟨v,r,g⟩,l⟩

end CostNetwork
end Xu
