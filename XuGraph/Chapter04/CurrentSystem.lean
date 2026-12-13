import XuGraph.Chapter04.CutValue
import XuGraph.Chapter02.ForestMinors

namespace Xu
open Matrix Finset
noncomputable section
variable {V E J : Type*} [DecidableEq V] [Fintype E]

namespace DGraph
variable (D : DGraph V E) {x y : V} {σ : ℝ} {g : E → ℝ}

def Current (x y : V) (σ : ℝ) (g : E → ℝ) :=
  D.CutVector g ∧ D.divergence g x = σ ∧ ∀ v, v ≠ x → v ≠ y → D.divergence g v = 0

theorem source_row (h : D.Current x y σ g) : ∑ a, D.realIncidence x a * g a = σ :=
  (D.divergence_incidence g x).symm.trans h.2.1

theorem internal_row (h : D.Current x y σ g) {v : V} (s : v ≠ x) (t : v ≠ y) :
    ∑ a, D.realIncidence v a * g a = 0 := (D.divergence_incidence g v).symm.trans (h.2.2 v s t)

variable [Fintype V] [Fintype J] {C : Matrix J E ℝ}

theorem zero_cycles (b : BasisMatrix C D.cycleSpace) :
    C *ᵥ g = 0 ↔ D.CutVector g := by
  rw [b.vanishes,← D.mem_cutSpace,D.cut_orthogonal]
  exact ⟨fun h f m => (dotProduct_comm _ _).trans (h f m),
    fun h f m => (dotProduct_comm _ _).trans (h f m)⟩

def supply (J : Type*) (x y : V) (σ : ℝ) : (Cofactor.Rest y ⊕ J) → ℝ :=
  Sum.elim (fun v => if v.val = x then σ else 0) fun _ => 0

theorem system (d : x ≠ y) (b : BasisMatrix C D.cycleSpace) :
    stack (D.reducedIncidence y) C *ᵥ g = supply J x y σ ↔ D.Current x y σ g := by
  constructor
  · intro m
    have e (v : V) (h : v ≠ y) : D.divergence g v = if v = x then σ else 0 := by
      rw [D.divergence_incidence]
      exact congrFun m (Sum.inl ⟨v,h⟩)
    exact ⟨(D.zero_cycles b).mp (funext fun j => congrFun m (.inr j)),
      (e x d).trans (if_pos rfl),fun v a h => (e v h).trans (if_neg a)⟩
  rintro ⟨a,u,r⟩
  funext i
  cases i with
  | inr j => exact congrFun ((D.zero_cycles b).mpr a) j
  | inl v =>
    change (D.realIncidence *ᵥ g) v.val = if v.val = x then σ else 0
    rw [← D.divergence_incidence]
    split
    · rename_i h;rw [h];exact u
    · rename_i h;exact r _ h v.property

theorem current_unique (c : D.Connected)
    {f : E → ℝ} (p : D.Current x y σ f) (q : D.Current x y σ g) : f = g := by
  have k : f-g ∈ D.cutSpace := D.cutSpace.sub_mem (D.mem_cutSpace.mpr p.1)
    (D.mem_cutSpace.mpr q.1)
  have l : f-g ∈ D.cycleSpace := by
    rw [D.cycle_orthogonal,← (D.reduced_basis c y).vanishes]
    funext v
    change (D.realIncidence *ᵥ (f-g)) v.val = 0
    rw [mulVec_sub,Pi.sub_apply,← D.divergence_incidence,← D.divergence_incidence]
    by_cases h : v.val = x
    · rw [h,p.2.1,q.2.1,sub_self]
    rw [p.2.2 _ h v.property,q.2.2 _ h v.property,sub_self]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp D.direct_sum.disjoint _ k l)

end DGraph

theorem CapacityNetwork.current {N : CapacityNetwork V E} {g : E → ℝ} (f : N.Flow g)
    (p : N.graph.CutVector g) : N.graph.Current N.source N.sink (N.value g) g :=
  ⟨p,rfl,f.2⟩

theorem signed_cramer {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
    (a : ∀ i j, SignedUnit (A i j)) {b : I → ℝ} (u : ∀ i, SignedUnit (b i)) :
    ∃ g : I → ℤ, A *ᵥ (fun i => (g i : ℝ)) = |A.det| • b := by
  have int (i : I) : ∃ z : ℤ, (z : ℝ) = A.cramer b i := by
    rw [cramer_apply]
    apply integral_minor
    intro k j
    rw [updateCol_apply]
    split
    · exact u k
    exact a k j
  choose f h using int
  have e : (fun i => (f i : ℝ)) = A.cramer b := funext h
  rcases le_total 0 A.det with p|p
  · exact ⟨f,by rw [e,mulVec_cramer,abs_of_nonneg p]⟩
  refine ⟨-f,?_⟩
  have r : (fun i => ((-f) i : ℝ)) = -A.cramer b := by
    funext i
    simp [h]
  rw [r,mulVec_neg,mulVec_cramer,abs_of_nonpos p,neg_smul]

namespace DGraph
variable (D : DGraph V E) [Fintype V] [DecidableEq E]

theorem integer_current (c : D.Connected) {x y : V} (d : x ≠ y) :
    ∃ g : E → ℤ, D.Current x y D.treeCount (fun e => (g e : ℝ)) := by
  obtain ⟨S,s⟩ := D.underlying.spanning_tree_iff.mpr (D.connected_underlying.mp c)
  let t := D.underlying.tree_as_forest s
  let J := ↥(Sᶜ : Finset E)
  let I := Cofactor.Rest y ⊕ J
  let H := stack (D.reducedIncidence y) (D.cycleMatrix t)
  obtain ⟨q⟩ := D.stacked_size (D.reduced_basis c y) (D.cycle_basis t)
  let A := H.submatrix id q
  have det : |A.det| = (D.treeCount : ℝ) :=
    D.stacked_incidence c y (D.cycle_basis t) (D.forest_unimodular t).2 q
  have sign (i j : I) : SignedUnit (A i j) := by
    cases i with
    | inl i => exact D.incidence_sign i.val (q j)
    | inr i => exact D.cycle_signs t i (q j)
  have u (i : I) : SignedUnit (supply J x y 1 i) := by
    cases i with
    | inl v =>
      change SignedUnit (if v.val = x then 1 else 0)
      split
      · exact .inr (.inl rfl)
      exact .inl rfl
    | inr => exact .inl rfl
  obtain ⟨g,eq⟩ := signed_cramer sign u
  refine ⟨g ∘ q.symm,(D.system d (D.cycle_basis t)).mp ?_⟩
  have e : |A.det| • supply J x y 1 = supply J x y (D.treeCount : ℝ) := by
    rw [det]
    funext i
    cases i <;> simp [supply,mul_ite]
  rw [e] at eq
  unfold A at eq
  rw [submatrix_mulVec_equiv] at eq
  exact eq

omit [DecidableEq E] in
theorem scale_current {x y : V} {σ : ℝ} {g : E → ℝ} (h : D.Current x y σ g) (k : ℝ) :
    D.Current x y (k*σ) (k • g) := by
  have eq (v : V) : D.divergence (k • g) v = k * D.divergence g v := by
    rw [D.divergence_incidence,D.divergence_incidence,mulVec_smul]
    rfl
  refine ⟨D.mem_cutSpace.mp (D.cutSpace.smul_mem k (D.mem_cutSpace.mpr h.1)),
    (eq _).trans (congrArg (k * ·) h.2.1),fun v a b => ?_⟩
  rw [eq,h.2.2 _ a b,mul_zero]

theorem existsUnique_current (c : D.Connected) {x y : V} (d : x ≠ y) (σ : ℝ) :
    ∃! g, D.Current x y σ g := by
  obtain ⟨g,h⟩ := D.integer_current c d
  have p : 0 < (D.treeCount : ℝ) :=
    Nat.cast_pos.mpr (D.underlying.treeCount_pos.mpr (D.connected_underlying.mp c))
  have u := D.scale_current h (σ/D.treeCount)
  rw [div_mul_cancel₀ _ p.ne'] at u
  exact ⟨_,u,fun _ k => D.current_unique c k u⟩

end DGraph

end
end Xu
