import XuGraph.Chapter02.Computation.IncidenceBounds

namespace Xu.Complexity.Stack

open Function Polynomial
variable {A B : Type} {Γ : Context A} {Δ : Context B} {f g : A → Word}
  {s : Store} {i j k n m : ℕ} {b : Bool}
variable {u v : A → ℕ} {p : Polynomial ℕ} {r : B → A}
open scoped Classical
noncomputable section
variable {P Q : A → Prop}
variable {F G : A → (ℕ → Bool) → Prop} {q : Polynomial ℕ}
variable {α β γ : Type} {f₀ : A → Valuation → α} {g₀ : A → Valuation → β}

def satTree (n m : ℕ) (L : LiteralTable) :=
  let N := places n m + 2*m
  packTree N (grid N N (incidence n m L))
    ((List.range N).map fun i => bit (i < places n m)) (n+m+m)

theorem flags_station (n m : ℕ) :
    flags (needs n m) = (List.range (places n m + 2*m)).map fun i => bit (i < places n m) := by
  unfold flags
  rw [← List.map_coe_finRange_eq_range,List.map_map]
  rfl

theorem incidence_graph (n m : ℕ) (L : LiteralTable) :
    ∃ (d : ℕ) (G : UGraph (stations n m) (Fin d)), G.Simple ∧ Realizes G L := by
  letI : Nonempty (stations n m) := ⟨rootNode n m⟩
  let H : SimpleGraph (stations n m) :=
    ⟨fun i j => incidence n m L i.val j.val,fun _ _ h => h.symm,⟨by
      intro i h
      exact h.elim (fun d => d.1.not_ge d.2.1) (fun d => d.1.not_ge d.2.1)⟩⟩
  exact simple_exists H

theorem satTree_iff (n m : ℕ) (L : LiteralTable) :
    satTree n m L ∈ steinerLanguage ↔ ∃ w, Satisfied n m L w := by
  obtain ⟨d,G,s,e⟩ := incidence_graph n m L
  have t : encodeSteiner G (needs n m) (n+m+m) = satTree n m L := by
    rw [pack_steiner,encode_eq_grid (R := incidence n m L) e,flags_station]
    rfl
  rw [← t,encoded_tree s,e.equivalence]

theorem Query.turn {L : Literals A} (h : Query Γ L) (s : Num Γ Γ.size)
    (n : Num Γ u) (m : Num Γ v) {a b : A → ℕ} (i : Num Γ a) (j : Num Γ b) :
    Test Γ (fun x => Stack.turn (u x) (v x) (L x) (a x) (b x)) := by
  have p := (n.add m).succ
  have z := j.sub p
  have t := z.div (.const 2)
  exact (i.lt p).and ((p.le j).and ((i.equal (.const 0)).or ((i.equal t.succ).or
    ((m.succ.le i).and (h.signed s (i.sub m.succ) t ((z.mod (.const 2)).equal (.const 0)))))))

theorem satTree_time : Efficient satTree := by
  intro A Γ u v L s n m h
  have p := (n.add m).succ
  have z := p.add ((Num.const 2).mul m)
  apply z.packOf _ _ ((n.add m).add m)
  · apply z.gridOf z (R := fun x => incidence (u x) (v x) (L x))
    intro B Δ r e i j hi hj _ _
    have a := (s.up e).eq (fun y => (e.size y).symm)
    have t : Query Δ (fun y => L (r y)) := h.pull e
    exact (t.turn a (n.up e) (m.up e) hi hj).or (t.turn a (n.up e) (m.up e) hj hi)
  · apply z.bits (F := fun x i => i < places (u x) (v x))
    intro B Δ r e i hi _
    exact hi.lt (p.up e)

theorem empty_no_tree : [] ∉ steinerLanguage := by
  rintro ⟨n,m,G,S,k,_,_,h,_⟩
  have := congrArg List.length h
  simp [pack_steiner,packTree] at this

theorem sat_to_steiner : Reduces cnfLanguage steinerLanguage :=
  satTree_time.reduction empty_no_tree satTree_iff

theorem steiner_complete : SteinerNPComplete :=
  ⟨steiner_np,hard_by_sat sat_to_steiner⟩

end

end Xu.Complexity.Stack
