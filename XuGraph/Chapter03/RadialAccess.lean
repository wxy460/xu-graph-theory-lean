import XuGraph.Chapter03.SimpleArcs

namespace Xu
open Set Metric Topology
noncomputable section

def RadialAccess (K : Set ℂ) (p : ℂ) :=
  ∃ (r : ℝ), 0 < r ∧ ∃ D : Set ℂ, IsOpen D ∧ Dense D ∧
    ∀ q ∈ ball p r, q ∈ D → ∀ z ∈ segment ℝ p q, z ∈ K → z = p

namespace RadialAccess
variable {K L : Set ℂ} {p : ℂ}

theorem mono (h : RadialAccess K p) (s : L ⊆ K) : RadialAccess L p := by
  obtain ⟨r,l,D,o,d,k⟩ := h
  exact ⟨r,l,D,o,d,fun _ a b _ m i => k _ a b _ m (s i)⟩

theorem union (h : RadialAccess K p) (a : RadialAccess L p) : RadialAccess (K ∪ L) p := by
  obtain ⟨r,l,D,o,d,k⟩ := h
  obtain ⟨s,t,B,u,i,j⟩ := a
  refine ⟨min r s,lt_min l t,D ∩ B,o.inter u,d.inter_of_isOpen_left i o,?_⟩
  intro q b m z c w
  exact w.elim (k q (ball_subset_ball (min_le_left _ _) b) m.1 z c)
    (j q (ball_subset_ball (min_le_right _ _) b) m.2 z c)

theorem of_closed (c : IsClosed K) (h : p ∉ K) : RadialAccess K p := by
  obtain ⟨r,b,m⟩ := Metric.isOpen_iff.mp c.isOpen_compl p h
  refine ⟨r,b,univ,isOpen_univ,dense_univ,fun _ q _ _ j a => ?_⟩
  exact (m ((convex_ball p r).segment_subset (mem_ball_self b) q j) a).elim

theorem singleton (x p : ℂ) : RadialAccess {x} p := by
  by_cases n : p = x
  · subst x;exact ⟨1,one_pos,univ,isOpen_univ,dense_univ,fun _ _ _ _ _ m => m⟩
  exact of_closed isClosed_singleton n

theorem finUnion {A : Type*} (S : Finset A) (f : A → Set ℂ)
    (h : ∀ i ∈ S, RadialAccess (f i) p) : RadialAccess (⋃ i ∈ S, f i) p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
             exact of_closed isClosed_empty (notMem_empty _)
  | @insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h _ (Finset.mem_insert_self _ _)).union (ih (fun i m => h i (Finset.mem_insert_of_mem m)))

theorem all {A : Type*} [Finite A] (f : A → Set ℂ)
    (h : ∀ i, RadialAccess (f i) p) : RadialAccess (⋃ i, f i) p := by
  letI := Fintype.ofFinite A
  simpa using finUnion Finset.univ f (p := p) (fun i _ => h i)

theorem finite (h : K.Finite) : RadialAccess K p := by
  letI := h.to_subtype
  apply (all (p := p) (fun x : ↥K => {x.val}) (fun _ => singleton _ _)).mono
  exact fun z m => mem_iUnion.mpr ⟨⟨z,m⟩,rfl⟩

def height (a b z : ℂ) := ((z-a)/(b-a)).im

theorem height_dense {a b : ℂ} (n : a ≠ b) : Dense {z | height a b z ≠ 0} := by
  apply Metric.dense_iff.mpr
  intro z r t
  by_cases k : height a b z = 0
  · let f (u : ℝ) := z + (u : ℂ)*Complex.I*(b-a)
    have c : Continuous f := by unfold f;fun_prop
    have m : f 0 ∈ ball z r := by simpa [f]
    obtain ⟨u,h,e⟩ := (dense_compl_singleton (0 : ℝ)).exists_mem_open
      (isOpen_ball.preimage c) ⟨0,m⟩
    have w : (f u-a)/(b-a) = (z-a)/(b-a) + (u : ℂ)*Complex.I := by
      dsimp [f]
      have l := sub_ne_zero.mpr n.symm
      field_simp
      ring
    refine ⟨f u,e,?_⟩
    change height a b (f u) ≠ 0
    unfold height at *
    rw [w,Complex.add_im,k]
    simpa using (show u ≠ 0 from h)
  exact ⟨z,mem_ball_self t,k⟩

theorem height_line (a b x y : ℂ) (t : ℝ) :
    height a b (AffineMap.lineMap x y t) = (1-t)*height a b x + t*height a b y := by
  have eq : (AffineMap.lineMap x y t - a)/(b-a) =
      ((1-t : ℝ) : ℂ)*((x-a)/(b-a)) + (t : ℂ)*((y-a)/(b-a)) := by
    rw [AffineMap.lineMap_apply_module]
    erw [Complex.real_smul,Complex.real_smul]
    push_cast
    ring
  simp only [height,eq,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero]

theorem line (a b p : ℂ) : RadialAccess (segment ℝ a b) p := by
  by_cases n : a = b
  · subst b;exact (singleton a p).mono (segment_same (𝕜 := ℝ) a).subset
  by_cases k : p ∈ segment ℝ a b
  · have zero (x : ℂ) (m : x ∈ segment ℝ a b) : height a b x = 0 := by
      obtain ⟨t,_,rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset m
      rw [height_line]
      simp [height,sub_ne_zero.mpr (Ne.symm n)]
    have c : Continuous (height a b) := by unfold height;fun_prop
    refine ⟨1,one_pos,{z | height a b z ≠ 0},isOpen_ne_fun c continuous_const,height_dense n,?_⟩
    intro q _ l z m j
    obtain ⟨t,_,rfl⟩ := (segment_eq_image_lineMap ℝ p q).subset m
    have r := zero _ j
    rw [height_line,zero _ k,mul_zero,zero_add] at r
    rw [(mul_eq_zero.mp r).resolve_right l,AffineMap.lineMap_apply_zero]
  apply of_closed _ k
  have c := (isCompact_range (Path.segment a b).continuous).isClosed
  rwa [Path.range_segment] at c

theorem access (a : RadialAccess K p) {U : Set ℂ} (o : IsOpen U)
    (c : p ∈ closure U) : ∃ q ∈ U, ∀ z ∈ segment ℝ p q, z ∈ K → z = p := by
  obtain ⟨r,n,D,_,d,b⟩ := a
  obtain ⟨u,m,e⟩ := Metric.mem_closure_iff.mp c r n
  have t : (U ∩ ball p r).Nonempty := ⟨u,m,mem_ball.mpr ((dist_comm _ _).trans_lt e)⟩
  obtain ⟨q,j,h,k⟩ := d.exists_mem_open (o.inter isOpen_ball) t
  exact ⟨q,h,b q k j⟩

end RadialAccess
end
end Xu
