import XuGraph.Chapter04.Auxiliary

namespace Xu
variable {V E : Type*} {x y : V}

theorem DGraph.origins (D : DGraph V E) (p : D.DirectedWalk x y) :
    p.vertices.dropLast = p.edges.map D.tail := by
  induction p with
  | nil => rfl
  | cons i t p ih =>
    have e : p.vertices ≠ [] := by cases p <;> simp [Chain.vertices]
    rw [Chain.vertices,List.dropLast_cons_of_ne_nil e,Chain.edges,List.map_cons,ih,DGraph.tail,t]

theorem DGraph.middle_origins (D : DGraph V E) (p : D.DirectedWalk x y) :
    p.interior = p.edges.tail.map D.tail := by
  cases p with
  | nil => rfl
  | cons i _ q => exact D.origins q

namespace CostNetwork
variable (C : CostNetwork V E) {f : E → ℝ}

theorem trim_returns (p : C.walk x y) (t : p.Path) :
    ∃ q : C.walk x y, q.edges.Sublist p.edges ∧ (q.edges.map Prod.fst).Nodup ∧
      C.charge q = C.charge p := by
  induction p with
  | nil => exact ⟨.nil _,.refl _,List.nodup_nil,rfl⟩
  | @cons x y z i h p ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp t.1
    have v : (p.edges.map C.net.graph.paired.tail).Nodup := by
      simpa only [DGraph.middle_origins,Chain.edges,List.tail_cons] using t.2
    have m : p.interior.Nodup := by
      rw [C.net.graph.paired.middle_origins]
      exact ((List.tail_sublist _).map _).nodup v
    obtain ⟨q,s,n,l⟩ := ih ⟨b,m⟩
    by_cases u : i.1 ∈ q.edges.map Prod.fst
    · obtain ⟨j,k,w⟩ := List.mem_map.mp u
      have d : j ≠ i := fun r => a (r ▸ s.subset k)
      have r : j = (i.1,!i.2) := by
        refine Prod.ext w ?_
        have ne : j.2 ≠ i.2 := fun e => d (Prod.ext w e)
        cases e : j.2 <;> cases g : i.2 <;> simp_all
      have e : C.net.graph.paired.ends j = (y,x) := by
        rw [r,show C.net.graph.paired.ends (i.1,!i.2) =
          (C.net.graph.paired.ends i).swap by rcases i with ⟨_,_|_⟩ <;> rfl,h]
        rfl
      cases q with
      | nil => simp [Chain.edges] at k
      | @cons y u₂ z j' o q =>
        have jx : j = j' := List.inj_on_of_nodup_map ((s.map _).nodup v) k
          List.mem_cons_self (by simp [DGraph.tail,e,o])
        subst j'
        rw [e] at o
        have id := (Prod.mk.inj o).2
        subst u₂
        refine ⟨q,((List.tail_sublist _).trans s).cons _,(List.nodup_cons.mp n).2,?_⟩
        simp only [charge,Chain.weight_cons] at l ⊢
        rw [← l,← add_assoc,show C.rate i + C.rate j = 0 by
          rw [r];rcases i with ⟨_,_|_⟩ <;> simp [rate],zero_add]
    refine ⟨.cons i h q,s.cons₂ i,List.nodup_cons.mpr ⟨u,n⟩,?_⟩
    simp only [charge,Chain.weight_cons] at l ⊢
    rw [l]

theorem trim_route {p : C.net.Route} (a : C.net.graph.paired.Allowed (C.available f) p)
    (t : p.Path) : ∃ q : C.net.Route, C.net.Incrementing f q ∧ C.charge q = C.charge p := by
  obtain ⟨q,s,n,z⟩ := C.trim_returns p t
  refine ⟨q,⟨⟨n,?_⟩,fun i b => a i (s.subset b)⟩,z⟩
  rw [C.net.graph.paired.middle_origins]
  have l := t.2
  rw [C.net.graph.paired.middle_origins] at l
  exact (s.tail.map _).nodup l

variable [Fintype E]

def AuxiliaryShortest (f : E → ℝ)
    (q : (C.auxiliary f).DirectedWalk C.net.source C.net.sink) :=
  q.Path ∧ ∀ r : (C.auxiliary f).DirectedWalk C.net.source C.net.sink, r.Path →
    q.pathWeight (C.auxWeight f) ≤ r.pathWeight (C.auxWeight f)

theorem path_prices (c : ℝ) :
    (∃ p : C.net.Route, C.net.Incrementing f p ∧ C.charge p = c) ↔
    ∃ q : (C.auxiliary f).DirectedWalk C.net.source C.net.sink,
      q.Path ∧ q.pathWeight (C.auxWeight f) = c := by
  constructor
  · rintro ⟨p,t,rfl⟩
    obtain ⟨q,a,b,l⟩ := C.auxiliary_walk (f := f) (p := p) t.2
    refine ⟨q,⟨List.Nodup.of_map Subtype.val ?_,?_⟩,l⟩
    · rw [b]
      exact List.Nodup.of_map _ t.1.1
    rw [Chain.interior,a]
    exact t.1.2
  rintro ⟨q,t,rfl⟩
  obtain ⟨p,g,a,b,l⟩ := C.auxiliary_project q
  rw [l]
  refine C.trim_route g ⟨?_,?_⟩
  · rw [Chain.Trail,← b]
    exact t.1.map Subtype.val_injective
  rw [Chain.interior,← a]
  exact t.2

theorem best_prices (c : ℝ) :
    (∃ p : C.net.Route, C.LeastRoute f p ∧ C.charge p = c) ↔
    ∃ q : (C.auxiliary f).DirectedWalk C.net.source C.net.sink,
      C.AuxiliaryShortest f q ∧ q.pathWeight (C.auxWeight f) = c := by
  constructor
  · rintro ⟨p,t,rfl⟩
    obtain ⟨q,a,b⟩ := (C.path_prices (f := f) _).mp ⟨p,t.1,rfl⟩
    refine ⟨q,⟨a,fun r l => ?_⟩,b⟩
    obtain ⟨s,u,v⟩ := (C.path_prices (f := f) _).mpr ⟨r,l,rfl⟩
    rw [b,← v]
    exact t.2 s u
  rintro ⟨q,t,rfl⟩
  obtain ⟨p,a,b⟩ := (C.path_prices (f := f) _).mpr ⟨q,t.1,rfl⟩
  refine ⟨p,⟨a,fun r l => ?_⟩,b⟩
  obtain ⟨s,u,v⟩ := (C.path_prices (f := f) _).mp ⟨r,l,rfl⟩
  rw [b,← v]
  exact t.2 s u

end CostNetwork
end Xu
