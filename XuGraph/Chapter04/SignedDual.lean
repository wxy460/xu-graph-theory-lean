import XuGraph.Chapter03.GeometricDual
import XuGraph.Chapter02.BondSides
import XuGraph.Chapter03.NeighborCycles
import XuGraph.Chapter02.SignedEdges

namespace Xu.DGraph
open scoped Classical
open Finset
noncomputable section
variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E] [DecidableEq V]
  [DecidableEq W] (D : DGraph V E) (K : DGraph W E)

def switch (s : E → ℝ) (u : ∀ e, s e = 1 ∨ s e = -1) : (E → ℝ) ≃ₗ[ℝ] (E → ℝ) where
  toFun f e := s e * f e
  invFun f e := s e * f e
  map_add' a b := funext fun i => mul_add _ _ _
  map_smul' a b := funext fun i => mul_left_comm _ _ _
  left_inv f := funext fun i => by
    change s i * (s i * f i) = _
    rcases u i with h|h <;> simp [h]
  right_inv f := funext fun i => by
    change s i * (s i * f i) = _
    rcases u i with h|h <;> simp [h]

def Coherent (s : E → ℝ) := ∃ u : ∀ i, s i = 1 ∨ s i = -1,
    D.cutSpace.map (switch s u).toLinearMap = K.cycleSpace

omit [Fintype E] [DecidableEq V] in
theorem depend_at (z : V → E → ℝ) (c : V → ℝ) (eq : ∑ v, c v • z v = 0)
    (supp : ∀ v i, ¬ D.Inc i v → z v i = 0) (i) (d : D.tail i ≠ D.head i) :
    c (D.tail i) * z (D.tail i) i + c (D.head i) * z (D.head i) i = 0 := by
  classical
  have a := congrFun eq i
  rw [sum_apply] at a
  change ∑ v, c v * z v i = 0 at a
  rw [← sum_pair (f := fun v => c v * z v i) d,← a]
  apply sum_subset (subset_univ _)
  intro v _ n
  rw [supp v i (by simpa [Inc,eq_comm] using n),mul_zero]

omit [Fintype E] [DecidableEq V] [Fintype V] in
theorem constant_sign (j : D.Connected) {a : V → ℝ}
    (b : ∀ e, a (D.head e) = a (D.tail e) ∨ a (D.head e) = -a (D.tail e))
    (p v : V) : a v = a p ∨ a v = -a p := by
  have k := j p v
  induction k with
  | refl => exact .inl rfl
  | @tail x y _ t ih =>
    have e : a y = a x ∨ a y = -a x := by
      rcases t with ⟨e,r⟩|⟨e,r⟩
      · simpa [tail,head,r] using b e
      have w : a x = a y ∨ a x = -a y := by simpa [tail,head,r] using b e
      exact w.imp Eq.symm (fun s => by rw [s,neg_neg])
    rcases e with e|e <;> rcases ih with t|t <;> simp [e,t]

omit [Fintype W] in
theorem coherent_of_cycles (j : D.Connected)
    (dim : Module.finrank ℝ K.cycleSpace = D.order - 1)
    (cycles : ∀ v, ∃ f ∈ K.cycleSpace, ∀ i, if D.Inc i v ∧ D.tail i ≠ D.head i then f i = 1 ∨ f i = -1 else f i = 0) :
    ∃ s, D.Coherent K s := by
  classical
  choose z hz supp using cycles
  let Z (v) : K.cycleSpace := ⟨z v,hz v⟩
  have n : ¬ LinearIndependent ℝ Z := by
    haveI := D.vertices
    have a := Fintype.card_pos (α := V)
    intro k
    have t := k.fintype_card_le_finrank
    rw [dim,order] at t
    omega
  obtain ⟨c,m,p,t⟩ := Fintype.not_linearIndependent_iff.mp n
  have eq : ∑ v, c v • z v = 0 := by
    simpa only [map_sum,map_smul,map_zero,Z,Submodule.subtype_apply] using
      congrArg K.cycleSpace.subtype m
  have off (v i) (h : ¬(D.Inc i v ∧ D.tail i ≠ D.head i)) : z v i = 0 := by simpa only [if_neg h] using supp v i
  have on (v i) (h : D.Inc i v ∧ D.tail i ≠ D.head i) : z v i = 1 ∨ z v i = -1 := by
    simpa only [if_pos h] using supp v i
  have f (i) := D.depend_at z c eq (fun v e n => off v e (fun a => n a.1)) i
  have b (e) : c (D.head e) = c (D.tail e) ∨ c (D.head e) = -c (D.tail e) := by
    by_cases d : D.tail e = D.head e
    · exact .inl (congrArg c d.symm)
    have r := f e d
    rcases on _ e ⟨.inl rfl,d⟩ with k|k <;> rcases on _ e ⟨.inr rfl,d⟩ with l|l <;>
      rw [k,l] at r <;> first | left; linarith | right; linarith
  let s (e) := if D.tail e = D.head e then 1 else c (D.tail e) / c p * z (D.tail e) e
  have u (e) : s e = 1 ∨ s e = -1 := by
    unfold s
    split
    · exact .inl rfl
    next d =>
      rcases D.constant_sign j b p (D.tail e) with k|k <;>
        rcases on _ e ⟨.inl rfl,d⟩ with l|l <;> rw [k,l] <;> simp [neg_div,div_self t]
  refine ⟨s,u,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · rw [Submodule.map_le_iff_le_comap,D.row_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨v,rfl⟩
    change switch s u (D.realIncidence.row v) ∈ K.cycleSpace
    have e : switch s u (D.realIncidence.row v) = (c v / c p) • z v := by
      funext i
      change s i * D.realIncidence v i = c v / c p * z v i
      by_cases d : D.tail i = D.head i
      · simp [realIncidence,incidence,d,off v i (fun t => t.2 d)]
      by_cases a : D.tail i = v
      · subst v
        simp [realIncidence,incidence,s,Ne.symm d,d]
      by_cases g : D.head i = v
      · subst v
        simp [realIncidence,incidence,a,s]
        field_simp
        linarith [f i d]
      simp [realIncidence,incidence,a,g,off v i (fun h => (not_or.mpr ⟨a,g⟩) h.1)]
    rw [e]
    exact K.cycleSpace.smul_mem _ (hz _)
  rw [LinearEquiv.finrank_map_eq,dim,D.cut_dimension,D.connected_iff_one.mp j]

theorem Coherent.dot {s : E → ℝ} (h : D.Coherent K s) (p : V → ℝ) (q : W → ℝ) :
    ∑ i, K.potentialDiff q i * (s i * D.potentialDiff p i) = 0 := by
  obtain ⟨u,b⟩ := h
  apply K.orthogonal (K.mem_cutSpace.mpr ⟨q,rfl⟩)
    (f := switch s u (D.potentialDiff p))
  rw [← b]
  exact ⟨_,D.mem_cutSpace.mpr ⟨p,rfl⟩,rfl⟩

theorem Coherent.dual {s : E → ℝ} (h : D.Coherent K s)
    {g} (m : g ∈ D.cycleSpace) : K.CutVector fun i => s i * g i := by
  obtain ⟨u,b⟩ := h
  apply K.mem_cutSpace.mp
  rw [K.cut_orthogonal,← b]
  rintro f ⟨a,k,rfl⟩
  rw [← D.orthogonal k m]
  apply sum_congr rfl
  intro i _
  change s i * g i * (s i * a i) = a i * g i
  rcases u i with t|t <;> rw [t] <;> ring

def acrossFaces (R : D.underlying.PlaneGraph) : DGraph R.Face E :=
  ⟨⟨R.exterior⟩,fun i => (R.firstFace i,R.secondFace i)⟩

omit [DecidableEq V] in
theorem across_connected (R : D.underlying.PlaneGraph) : (D.acrossFaces R).Connected :=
  (connected_underlying _).mpr R.dual_connected

theorem signed_dual (R : D.underlying.PlaneGraph) [Fintype R.Face] [DecidableEq R.Face]
    (j : D.underlying.ThreeConnected) :
    ∃ s, D.Coherent (D.acrossFaces R) s := by
  classical
  have t := j.1
  change 4 ≤ Fintype.card V at t
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  apply D.coherent_of_cycles _ ((connected_underlying _).mpr j.2.1)
  · rw [cycle_dimension,connected_iff_one _ |>.mp (D.across_connected R)]
    have a := R.euler j.2.1
    rw [← R.dual_order] at a
    change D.order + (D.acrossFaces R).order = (D.acrossFaces R).size + 2 at a
    change 4 ≤ D.order at t
    omega
  intro v
  obtain ⟨w,k⟩ := exists_ne v
  have c := (R.bond_cycle _).mp ((D.underlying.bond_iff_joined j.2.1
    (Set.singleton_nonempty v) ⟨w,k⟩).mpr ⟨UGraph.Joined.singleton _ _,j.2.2.1 v⟩)
  obtain ⟨f,m,q⟩ := (D.acrossFaces R).signed_cycle c
  refine ⟨f,m,fun i => ?_⟩
  have iff : i ∈ D.underlying.cutFin {v} ↔ D.Inc i v ∧ D.tail i ≠ D.head i := by
    rw [D.underlying.mem_cutFin,D.underlying.sides
      (show D.underlying.ends i = s(D.tail i,D.head i) from rfl)]
    simp only [Set.mem_singleton_iff,Inc]
    grind
  split
  · exact q.1 _ (iff.mpr ‹_›)
  exact q.2 _ (mt iff.mp ‹_›)

end
end Xu.DGraph
