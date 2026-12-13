import XuGraph.Chapter04.SignedDual
import XuGraph.Chapter04.CurrentSystem

namespace Xu.DGraph
open Matrix Finset
noncomputable section
open scoped Classical
variable {V E : Type*} (D : DGraph V E) (x y : V) (σ : ℝ) (g : E → ℝ)

def terminalGraph : DGraph V (Option E) := ⟨D.vertices,fun i =>
  match i with
  | none => (x,y)
  | some a => D.ends a⟩

def terminalCurrent : Option E → ℝ
  | none => -σ
  | some a => g a

def live [Fintype E] := univ.filter fun a => g a ≠ 0

variable {x y σ g} [Fintype E] [Fintype V] [DecidableEq V]

theorem terminal_cycle (h : D.Current x y σ g) (d : x ≠ y)
    (j : (D.terminalGraph x y).underlying.Connected) :
    terminalCurrent σ g ∈ (D.terminalGraph x y).cycleSpace := by
  let A := D.terminalGraph x y
  rw [A.cycle_orthogonal,← (A.reduced_basis (A.connected_underlying.mpr j) y).vanishes]
  funext v
  change (A.realIncidence *ᵥ terminalCurrent σ g) v.val = 0
  have s := v.property
  rw [← A.divergence_incidence,divergence,Fintype.sum_option]
  change ((if x = v.val then -σ else 0) - (if y = v.val then -σ else 0)) +
    D.divergence g v.val = 0
  by_cases e : v.val = x
  · rw [e,h.2.1,if_pos rfl,if_neg d.symm,sub_zero,neg_add_cancel]
  rw [h.2.2 _ e s,if_neg (Ne.symm e),if_neg (Ne.symm s),sub_zero,add_zero]

theorem current_work {p : V → ℝ} (d : x ≠ y) (j : (D.terminalGraph x y).underlying.Connected)
    (h : D.Current x y σ g) (f : D.potentialDiff p = g) :
    ∑ i, g i ^ 2 = σ * (p x - p y) := by
  have t := (D.terminalGraph x y).orthogonal
    ((D.terminalGraph x y).mem_cutSpace.mpr ⟨p,rfl⟩) (D.terminal_cycle h d j)
  rw [dotProduct,Fintype.sum_option] at t
  change (p x - p y) * -σ + ∑ i, D.potentialDiff p i * g i = 0 at t
  rw [f] at t
  simp only [pow_two]
  linarith

omit [Fintype V] in
theorem live_ne (h : D.Current x y σ g) (w : 0 < σ) : (live g).Nonempty := by
  by_contra m
  have t : ∀ i, g i = 0 := fun i => Classical.byContradiction fun n => m ⟨i,mem_filter.mpr ⟨mem_univ _,n⟩⟩
  exact w.ne (by simpa [divergence,t] using h.2.1)

theorem positive_drop {p : V → ℝ} (d : x ≠ y) (j : (D.terminalGraph x y).underlying.Connected)
    (h : D.Current x y σ g) (w : 0 < σ) (f : D.potentialDiff p = g) :
    0 < p x - p y := by
  obtain ⟨i,m⟩ := D.live_ne h w
  have t := sum_pos' (s := univ) (f := fun e => g e ^ 2) (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sq_pos_of_ne_zero (mem_filter.mp m).2⟩
  rw [D.current_work d j h f] at t
  exact pos_of_mul_pos_right t w.le

omit [DecidableEq V] in
theorem internal_drop {p : V → ℝ} (j : (D.terminalGraph x y).underlying.ThreeConnected)
    (a : 0 < p x - p y) :
    ∃ i, D.potentialDiff p i ≠ 0 ∧
      ∃ v, v ≠ x ∧ v ≠ y ∧ D.Inc i v := by
  classical
  have b := j.1
  change 4 ≤ Fintype.card V at b
  have r : ({x,y} : Finset V)ᶜ.Nonempty :=
    card_pos.mp (by rw [card_compl];have t : ({x,y} : Finset V).card ≤ 2 := card_le_two;omega)
  obtain ⟨z,m⟩ := r
  simp only [mem_compl,mem_insert,mem_singleton,not_or] at m
  have d : x ≠ y := by rintro rfl;simp at a
  by_contra! e
  have k (u v : V) (eq : u = x ∧ v = y ∨ u = y ∧ v = x) (n : z ≠ v) (ne : u ≠ v) :
      p u = p z := by
    refine j.2.2.1 v (fun i => p i = p z) ?_ z n u ne rfl
    rintro i (f : i ≠ v) l (g : l ≠ v) ⟨_|i',h⟩
    · rcases Sym2.eq_iff.mp (show s(x,y) = s(i,l) from h) with s|s <;> grind
    have o : p (D.tail i') = p (D.head i') := by
      by_contra t
      have prop := e i' (sub_ne_zero.mpr t)
      rcases Sym2.eq_iff.mp (show s(D.tail i',D.head i') = s(i,l) from h) with s|s <;>
        simp only [Inc] at prop <;> grind
    rcases Sym2.eq_iff.mp (show s(D.tail i',D.head i') = s(i,l) from h) with s|s <;> grind
  exact (sub_pos.mp a).ne ((k _ _ (.inr ⟨rfl,rfl⟩) m.1 d.symm).trans
    (k _ _ (.inl ⟨rfl,rfl⟩) m.2 d).symm)

theorem live_count (d : x ≠ y) (j : (D.terminalGraph x y).underlying.ThreeConnected)
    (h : D.Current x y σ g) (w : 0 < σ) : 2 ≤ (live g).card := by
  obtain ⟨p,f⟩ := h.1
  obtain ⟨i,u,v,a,b,m⟩ := D.internal_drop j (D.positive_drop d j.2.1 h w f)
  have diff : D.tail i ≠ D.head i := fun e => u (sub_eq_zero.mpr (congrArg p e))
  rw [f] at u
  have k : i ∈ live g := mem_filter.mpr ⟨mem_univ _,u⟩
  by_contra t
  have r (l) (e : l ≠ i) : g l = 0 := by
    by_contra n
    exact t (one_lt_card.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,n⟩,i,k,e⟩)
  have eq := h.2.2 v a b
  rw [divergence,sum_eq_single_of_mem i (mem_univ _)] at eq
  · rcases m with rfl|rfl <;> simp [diff,Ne.symm diff,u] at eq
  intro l _ n
  simp [r l n]

end
end Xu.DGraph
