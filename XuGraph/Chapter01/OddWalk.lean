import XuGraph.Chapter01.Cycles

namespace Xu.Chain
variable {V E : Type*} {R : E → V → V → Prop} {ends : E → Sym2 V} {x y : V}

theorem edge_repeat (ok : Compatible R ends) (p : Chain R x y) (nd : p.Simple)
    {e : E} (a : R e y x) (m : e ∈ p.edges) : p.length = 1 := by
  cases p with
  | nil => cases m
  | @cons x z y f b q =>
    obtain ⟨nz,nq⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl | h
    · have eq : z = y := by
        rcases Sym2.eq_iff.mp ((ok b).symm.trans (ok a)) with ⟨l,r⟩|⟨_,r⟩
        · exact r.trans l
        · exact r
      have zero := Nat.eq_zero_of_not_pos fun pos => q.simple_endpoints nq pos eq
      exact congrArg Nat.succ zero
    · exact (nz (q.vertex_of_edge ok h (show x ∈ ends e by rw [ok a];simp))).elim

theorem cycle_cons (ok : Compatible R ends) {e : E} (a : R e x y)
    (p : Chain R y x) (nd : p.Simple) (n : p.length ≠ 1) :
    (cons e a p).IsCycle := by
  refine ⟨Nat.succ_pos _,nd,List.nodup_cons.mpr ⟨?_,(p.simple_path ok nd).1⟩⟩
  exact fun h => n (p.edge_repeat ok nd a h)

theorem reduced_cycle (ok : Compatible R ends) (p : Chain R x x) (h : p.vertices.tail.Nodup)
    (pos : 0 < p.length) (n : p.length ≠ 2) : p.IsCycle := by
  cases p with
  | nil => exact (Nat.lt_irrefl 0 pos).elim
  | cons e a q => exact cycle_cons ok a q h (fun eq => n (congrArg Nat.succ eq))

theorem even_closed_of_no_odd (ok : Compatible R ends) (h : ¬HasOddCycle R)
    (p : Chain R x x) : Even p.length := by
  obtain ⟨L,red,perm⟩ := p.decompose
  rw [length,perm.length_eq]
  clear perm
  induction L with
  | nil => exact ⟨0,rfl⟩
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append]
    refine Even.add ?_ (ih (fun b hb => red b (List.mem_cons_of_mem _ hb)))
    obtain ⟨pos,nd⟩ := red a List.mem_cons_self
    change Even a.walk.length
    by_contra ne
    have diff : a.walk.length ≠ 2 := fun e => ne (e ▸ even_two)
    exact h ⟨a.base,a.walk,a.walk.reduced_cycle ok nd pos diff,Nat.not_even_iff_odd.mp ne⟩

theorem odd_cycle_iff_circuit (ok : Compatible R ends) :
    HasOddCycle R ↔ HasOddCircuit R := by
  refine ⟨?_,?_⟩
  · rintro ⟨x,p,h,odd⟩
    exact ⟨x,p,h.circuit,odd⟩
  · rintro ⟨x,p,_,odd⟩
    exact by_contra fun h => (Nat.not_even_iff_odd.mpr odd) (even_closed_of_no_odd ok h p)

theorem parity_of_coloring (f : V → Bool) (col : ∀ ⦃e u v⦄, R e u v → f u ≠ f v)
    (p : Chain R x y) : Even p.length ↔ f x = f y := by
  induction p with
  | nil => exact iff_of_true ⟨0,rfl⟩ rfl
  | @cons x z y e a q ih =>
    change Even (q.length+1) ↔ _
    rw [Nat.even_add_one,ih]
    have ne := col a
    cases hx : f x <;> cases hz : f z <;> cases hy : f y <;> simp_all

theorem no_odd_of_coloring (f : V → Bool) (col : ∀ ⦃e u v⦄, R e u v → f u ≠ f v) :
    ¬HasOddCycle R := by
  rintro ⟨x,p,_,odd⟩
  exact Nat.not_even_iff_odd.mpr odd ((parity_of_coloring f col p).mpr rfl)

theorem color_by_parity (base : V → V)
    (paths : ∀ v, Nonempty (Chain R (base v) v))
    (back : ∀ v, Nonempty (Chain R v (base v)))
    (same : ∀ ⦃e u v⦄, R e u v → base u = base v)
    (ok : Compatible R ends) (h : ¬HasOddCycle R) :
    ∃ f : V → Bool, ∀ ⦃e u v⦄, R e u v → f u ≠ f v := by
  classical
  let P := fun v => (paths v).some
  refine ⟨fun v => decide (Even (P v).length),?_⟩
  intro e u v a eq
  obtain ⟨q⟩ := back v
  have pv := even_closed_of_no_odd ok h ((P v).append q)
  rw [append_length] at pv
  have returnPath (b : V) (p : Chain R b u) (hb : b = base v) :
      Even (p.length + (q.length+1)) := by
    subst b
    simpa only [append_length] using even_closed_of_no_odd ok h (p.append (.cons e a q))
  have pu := returnPath _ (P u) (same a)
  have par : Even (P u).length ↔ Even (P v).length := by simpa using eq
  rw [Nat.even_add,par,Nat.even_add_one] at pu
  rw [Nat.even_add] at pv
  tauto

end Xu.Chain
