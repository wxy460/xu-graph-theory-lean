import XuGraph.Chapter04.SearchGuarantees

namespace Xu.FlowTable
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ) {f : Fin m → ℕ}
  {l : List (Fin m × Bool)}

theorem valid_of_flow (h : T.network.Flow (lift f)) : T.Valid f := by
  refine ⟨fun i => Nat.cast_le (α := ℝ) |>.mp (h.1 i).2,fun v x y => ?_⟩
  have r := h.2 v x y
  rw [T.net_lift,sub_eq_zero] at r
  exact_mod_cast r

theorem valid_zero : T.Valid 0 := T.valid_of_flow (by
  rw [show lift (0 : Fin m → ℕ) = 0 by ext;simp [lift]]
  exact T.network.zero_flow)

theorem cycle_amount (h : T.Valid f) {x} (p : T.graph.paired.DirectedWalk x x) (a : 0 < p.length) :
    ((Marking.amount T.limit f p.edges : ℕ) : ℝ) = (T.priced b).room (lift f) p a := by
  have u : ∀ e, (T.limit e : ℝ) = T.network.weight e := fun _ => rfl
  have v : T.network.Bounded ((Nat.cast : ℕ → ℝ) ∘ f) := (T.valid h).1.1
  have r (s : ℝ) : s ≤ (Marking.amount T.limit f p.edges : ℕ) ↔
      ∀ i ∈ p.edges, s ≤ T.network.residual (lift f) i := by
    cases e : p.edges with
    | nil => exact (List.ne_nil_of_length_pos a e).elim
    | cons i l =>
      rw [Marking.amount,Marking.fold_bound Marking.nat_arithmetic u v,
        Marking.slack_cast Marking.nat_arithmetic u v]
      simp
      rfl
  obtain ⟨i,m,k⟩ := (T.priced b).room_attained (p := p) (f := lift f) a
  exact le_antisymm (((r _).mp le_rfl i m).trans k.le) ((r _).mpr ((T.priced b).room_lower a))

theorem cycle_revision (h : T.Valid f) {x} {p : T.graph.paired.DirectedWalk x x}
    (a : (T.priced b).AugmentingCycle (lift f) p) :
    lift (Marking.revise T.limit f p.edges) =
    (T.priced b).revise (lift f) p ((T.priced b).room (lift f) p a.1) := by
  let C := T.priced b
  have pos := (C.augmenting_iff a.1 a.2.1).mp a
  have v := (C.preserve (T.valid h).1 a pos.le le_rfl).1
  funext e
  let s := Marking.amount T.limit f p.edges
  let i := if (e,false) ∈ p.edges then s else 0
  let j := if (e,true) ∈ p.edges then s else 0
  have z : ((f e + i : ℕ) : ℝ) - j =
      (T.priced b).revise (lift f) p ((T.priced b).room (lift f) p a.1) e := by
    rw [(T.priced b).directions]
    simp only [i,j,s,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero,lift,T.cycle_amount b h p a.1]
    rfl
  have l := Nat.cast_le (α := ℝ) |>.mp (sub_nonneg.mp ((v.1 e).1.trans z.ge))
  exact (Nat.cast_sub l).trans z

theorem negative_step (h : T.Valid f) (a : T.findNegative b f = some l) :
    (T.priced b).Cancel (lift (Marking.revise T.limit f l)) (lift f) := by
  obtain ⟨x,p,rfl,t,k⟩ := T.found_cycle b h a
  exact ⟨x,p,t,k,T.cycle_revision b h t⟩

theorem cost_step (h : T.Valid f) (a : T.byCost b f = some l)
    (v : (T.priced b).Cheapest (lift f)) :
    (T.priced b).Successive (lift (Marking.revise T.limit f l)) (lift f) := by
  obtain ⟨p,rfl,t⟩ := T.found_route b h a v
  refine ⟨v,p,t,?_⟩
  exact Marking.revision_cast (N := T.network) (c := T.limit) (f := f)
    Marking.nat_arithmetic (fun _ => rfl) (T.valid h).1 (p := p) ⟨t.1,t.2.1.1⟩

end Xu.FlowTable
