import XuGraph.Chapter07.CayleySixTable

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

namespace Six

def record (D : Board → Board → Bool) : Rows :=
  ((D (false,0) (false,1),D (false,0) (false,2)),
   (D (true,0) (true,1),D (true,0) (true,2)),
   (D (false,0) (true,0),D (false,0) (true,1),D (false,0) (true,2)),
   (D (true,0) (false,0),D (true,0) (false,1),D (true,0) (false,2)))

theorem record_first (D : Board → Board → Bool) (a : ∀ x, D x x = false) (b c : Bool)
    (i : Fin 3) : entry (record D) b c i = D (b,0) (c,i) := by
  cases b <;> cases c <;> fin_cases i <;> first | rfl | exact (a _).symm

theorem record_all (D : Board → Board → Bool) (a : ∀ x, D x x = false)
    (m : ∀ b c i j, D (b,i+1) (c,j+1) = D (b,i) (c,j)) (x y : Board) :
    table (record D) x y = D x y := by
  obtain ⟨b,i⟩ := x
  obtain ⟨c,j⟩ := y
  change entry (record D) b c (j-i) = _
  rw [record_first _ a]
  have e (s t : Fin 3) : D (b,s) (c,t) = D (b,s+1) (c,t+1) := (m b c s t).symm
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact e 0 _
    | exact (e 0 _).trans (e _ _)

theorem represent [Finite V] (l : ∀ x, ¬R x x) (t : PointTransitive R) (sz : Nat.card V = 6)
    (u : V) : ∃ (f : Board ≃ V) (a : Rows), ∀ x y, table a x y = true ↔ R (f x) (f y) := by
  let P : Sylow 3 (relGroup R) := Classical.arbitrary _
  obtain ⟨g,f,h⟩ := label_orbits sz (show Full (relGroup R) u from t u) P
  let D (x y : Board) := decide (R (f x) (f y))
  have d (x : Board) : D x x = false := decide_eq_false (l _)
  have m (b c : Bool) (i j : Fin 3) : D (b,i+1) (c,j+1) = D (b,i) (c,j) := by
    simp only [D,h]
    exact decide_eq_decide.mpr (g.val.property _ _).symm
  refine ⟨f,record D,fun x y => ?_⟩
  rw [record_all _ d m]
  exact decide_eq_true_iff

theorem equal_counts {f : Board ≃ V} {a : Rows}
    (h : ∀ x y, table a x y = true ↔ R (f x) (f y)) (t : PointTransitive R) :
    out a false = out a true ∧ into a false = into a true ∧ closed a false = closed a true := by
  obtain ⟨g,hg⟩ := t (f (false,0)) (f (true,0))
  let p := (f.trans g.val).trans f.symm
  have ht : p (false,0) = (true,0) := by simp [p,hg]
  have s (x y) : table a x y = table a (p x) (p y) := by
    apply Bool.eq_iff_iff.mpr
    rw [h,h]
    simpa only [p,Equiv.trans_apply,Equiv.apply_symm_apply] using g.property (f x) (f y)
  have first (y) : table a (false,0) y = table a (true,0) (p y) := by
    simpa only [ht] using s (false,0) y
  have last (y) : table a y (false,0) = table a (p y) (true,0) := by
    simpa only [ht] using s y (false,0)
  refine ⟨Fintype.sum_equiv p _ _ (fun y => congrArg Bool.toNat (first y)),
    Fintype.sum_equiv p _ _ (fun y => congrArg Bool.toNat (last y)),?_⟩
  unfold closed
  apply Fintype.sum_equiv p
  intro y
  apply Fintype.sum_equiv p
  intro z
  rw [first,last,s y z]

end Six

end Cayley.Small

end
end Xu
