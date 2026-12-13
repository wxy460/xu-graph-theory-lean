import XuGraph.Chapter05.SaturateLargest

namespace Xu.UGraph
open Set
open scoped Classical
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E}
  {k : ℕ} {M : Set E} {F : Fin k → Set E}

def MatchingPartition (G : UGraph V E) {I : Type*} (F : I → Set E) :=
  (∀ i, G.FreeEdges (F i)) ∧ (∀ e, ∃! i, e ∈ F i)

def EdgeClasses (G : UGraph V E) {I : Type*} (f : E → I) :=
  ∀ i, G.FreeEdges {e | f e = i}

theorem EdgeClasses.partition {f : E → Fin k} (h : G.EdgeClasses f) :
    G.MatchingPartition (fun i => {e | f e = i}) :=
  ⟨h,fun e => ⟨f e,rfl,fun _ eq => Eq.symm eq⟩⟩

theorem MatchingPartition.disjoint (h : G.MatchingPartition F) :
    Pairwise (fun i j => Disjoint (F i) (F j)) :=
  fun _ _ n => disjoint_left.mpr fun e a b => n ((h.2 e).unique a b)

theorem MatchingPartition.cover (h : G.MatchingPartition F) : ⋃ i, F i = univ :=
  eq_univ_of_forall (fun e => mem_iUnion.mpr (h.2 e).exists)

def off (G : UGraph V E) (M : Set E) : UGraph V {e // e ∉ M} :=
  ⟨G.vertices,fun e => G.ends e.1⟩

def Sides.off (B : G.Sides) (M : Set E) : (G.off M).Sides :=
  ⟨B.X,B.Y,B.xne,B.yne,B.apart,B.total,fun e => B.cross e.1⟩

theorem combine_classes (m : G.FreeEdges M) {f : {e // e ∉ M} → Fin k}
    (h : (G.off M).EdgeClasses f) :
    G.EdgeClasses (fun e => if a : e ∈ M then (0 : Fin (k+1)) else (f ⟨e,a⟩).succ) := by
  intro i e a g b x r t
  simp only [mem_setOf] at a b
  have w := a.trans b.symm
  by_cases u : e ∈ M
  · by_cases j : g ∈ M
    · exact m u j r t
    simp [u,j] at w
    exact (Fin.succ_ne_zero _ w.symm).elim
  by_cases j : g ∈ M
  · simp [u,j] at w
  simp [u,j] at w
  exact congrArg Subtype.val (h (f ⟨g,j⟩) (e := ⟨e,u⟩) (f := ⟨g,j⟩) (x := x) w rfl r t)

variable [Fintype E] [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem degree_off (G : UGraph V E) (M : Set E) (x : V) :
    (G.off M).degree x + (∑ e ∈ M.toFinset, multiplicity x (G.ends e)) = G.degree x := by
  have t : (G.off M).degree x =
      ∑ e ∈ (Mᶜ).toFinset, multiplicity x (G.ends e) := by
    exact (Finset.sum_subtype ((Mᶜ).toFinset) (p := fun e => e ∉ M)
      (fun _ => mem_toFinset) (fun e => multiplicity x (G.ends e))).symm
  rw [t,Set.toFinset_compl,add_comm,← Finset.sum_union disjoint_compl_right,Finset.union_compl]
  rfl

theorem PeakMatching.remove (m : G.PeakMatching M) (a : G.maxDegree ≤ k+1) :
    (G.off M).maxDegree ≤ k := by
  refine Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ fun x _ => ?_
  have t := G.degree_off M x
  have w := G.degree_top x
  by_cases q : G.degree x = G.maxDegree
  · obtain ⟨e,j,b⟩ := m.2 x q
    have z : 0 < ∑ f ∈ M.toFinset, multiplicity x (G.ends f) :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨e,mem_toFinset.mpr j,
        by rw [G.mult_inc m.1.1.1];simp [b]⟩
    omega
  omega

theorem Sides.classes (B : G.Sides) (a : G.maxDegree ≤ k) :
    ∃ f : E → Fin k, G.EdgeClasses f := by
  induction k generalizing E with
  | zero =>
    cases isEmpty_or_nonempty E with
    | inl i => exact ⟨isEmptyElim,fun j => j.elim0⟩
    | inr i => exact (G.peak_pos.not_ge a).elim
  | succ k ih =>
    cases isEmpty_or_nonempty E with
    | inl i => exact ⟨isEmptyElim,fun _ e => isEmptyElim e⟩
    | inr i =>
      obtain ⟨M,t⟩ := B.peak_exists
      obtain ⟨_,w⟩ := ih (B.off M) (t.remove a)
      exact ⟨_,combine_classes t.1.1.free w⟩

theorem Sides.partition (B : G.Sides) (a : G.maxDegree ≤ k) :
    ∃ F : Fin k → Set E, G.MatchingPartition F := by
  obtain ⟨_,h⟩ := B.classes a
  exact ⟨_,h.partition⟩

end Xu.UGraph
