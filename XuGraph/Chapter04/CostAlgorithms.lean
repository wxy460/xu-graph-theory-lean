import XuGraph.Chapter04.CostIterations

namespace Xu.FlowTable
variable {n m : ℕ} (T : FlowTable n m) (b : Fin m → ℤ)

def purge (f : Fin m → ℕ) :=
  T.calculate (T.findNegative b) ((T.costLeft b f).toNat+1) f

def increase (f : Fin m → ℕ) :=
  T.calculate (T.byCost b) ((T.capacityLeft f).toNat+1) f

def klein := T.purge b (T.run 0).last.flow

def successive := T.increase b (T.purge b 0).result

theorem purge_correct {f} (h : T.Valid f) :
    T.Execution (T.findNegative b) f (T.purge b f) ∧
    T.Valid (T.purge b f).result ∧
    T.network.value (lift (T.purge b f).result) = T.network.value (lift f) ∧
    (T.priced b).Cheapest (lift (T.purge b f).result) := by
  let I := fun g => T.Valid g ∧ T.network.value (lift g) = T.network.value (lift f)
  have step (g) (a : I g) (l) (u : T.findNegative b g = some l) :
      I (Marking.revise T.limit g l) ∧ T.costLeft b (Marking.revise T.limit g l) < T.costLeft b g := by
    have w := T.negative_step b a.1 u
    obtain ⟨v,t⟩ := (T.priced b).same_value (T.valid a.1).1 w
    exact ⟨⟨T.valid_of_flow v,t.trans a.2⟩,T.cheaper_table b w⟩
  obtain ⟨r,t,z⟩ := T.calculate_correct (T.findNegative b) I (T.costLeft b)
    (fun _ i => T.cost_left_nonneg b i.1) step (f := f) ⟨h,rfl⟩
    (k := (T.costLeft b f).toNat+1) (by omega)
  exact ⟨r,t.1,t.2,(T.no_negative b t.1).mp z⟩

theorem increase_correct {f} (h : (T.priced b).Cheapest (lift f)) :
    T.Execution (T.byCost b) f (T.increase b f) ∧
    (T.priced b).Optimal (lift (T.increase b f).result) := by
  let I := fun g => (T.priced b).Cheapest (lift g)
  have step (g) (a : I g) (l) (u : T.byCost b g = some l) :
      I (Marking.revise T.limit g l) ∧
      T.capacityLeft (Marking.revise T.limit g l) < T.capacityLeft g := by
    have w := T.cost_step b (T.valid_of_flow a.1) u a
    exact ⟨((T.priced b).successive_gain w).1,T.greater_table b w⟩
  obtain ⟨r,t,z⟩ := T.calculate_correct (T.byCost b) I T.capacityLeft
    (fun _ i => T.capacity_left_nonneg (T.valid_of_flow i.1)) step (f := f) h
    (k := (T.capacityLeft f).toNat+1) (by omega)
  exact ⟨r,(T.no_route b (T.valid_of_flow t.1)).mp z,t⟩

theorem klein_solution :
    T.Execution (T.findNegative b) (T.run 0).last.flow (T.klein b) ∧
    (T.priced b).Optimal (lift (T.klein b).result) := by
  obtain ⟨_,_,_,a,_⟩ := T.correct T.valid_zero
  obtain ⟨w,_,v,t⟩ := T.purge_correct b (T.valid_of_flow (f := (T.run 0).last.flow) a.1)
  exact ⟨w,⟨t.1,fun g h => (a.2 g h).trans v.ge⟩,t⟩

theorem successive_solution :
    T.Execution (T.findNegative b) 0 (T.purge b 0) ∧
    T.Execution (T.byCost b) (T.purge b 0).result (T.successive b) ∧
    (T.priced b).Optimal (lift (T.successive b).result) := by
  obtain ⟨w,_,_,b⟩ := T.purge_correct b T.valid_zero
  exact ⟨w,T.increase_correct _ b⟩

theorem both :
    T.quantity (T.klein b).result = T.quantity (T.successive b).result ∧
    expense b (T.klein b).result = expense b (T.successive b).result := by
  have a := (T.klein_solution b).2
  have u := (T.successive_solution b).2.2
  have e : T.network.value (lift (T.klein b).result) =
      T.network.value (lift (T.successive b).result) :=
    (u.1.2 _ a.1.1).antisymm (a.1.2 _ u.1.1)
  have l := (a.2.2 _ u.1.1 e.symm).antisymm (u.2.2 _ a.1.1 e)
  rw [T.expense_eq,T.expense_eq] at l
  rw [← T.quantity_eq,← T.quantity_eq] at e
  exact ⟨by exact_mod_cast e,by exact_mod_cast l⟩

end Xu.FlowTable
