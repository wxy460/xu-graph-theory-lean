import XuGraph.Chapter03.FaceDegrees

namespace Xu.UGraph.Representation
open Set PlaneLog
open scoped Classical
noncomputable section
variable {V E : Type*} {G : UGraph V E} {R : G.PlaneGraph}

theorem LogLift.erase {f : ℂ → ℂ} {a : E → ℤ} (h : R.LogLift f a) (e : E) :
    (R.erase e).LogLift f (fun i => a i.val) := by
  obtain ⟨p,q,u,c,v,s,t⟩ := h
  exact ⟨p,fun i => q i.val,u,fun i => c i.val,fun i => v i.val,fun i => s i.val,
    fun i => t i.val⟩

variable (R)

def unitClass (e : E) := R.gradient.range.mkQ (Pi.single e 1)

theorem class_off_edge (e : E) (a : E → ℤ) (p : V → ℤ)
    (h : ∀ i, i ≠ e → a i = p (R.first i) - p (R.last i)) :
    ∃ k : ℤ, R.edgeClass a = (k : ℚ) • R.unitClass e := by
  refine ⟨a e - (p (R.first e) - p (R.last e)),?_⟩
  rw [edgeClass,unitClass,← map_smul,Submodule.mkQ_apply,Submodule.mkQ_apply,
    Submodule.Quotient.eq,LinearMap.mem_range]
  refine ⟨fun v => (p v : ℚ),?_⟩
  funext i
  change (p (R.first i) : ℚ) - p (R.last i) = _
  by_cases eq : i = e
  · subst i
    simp
  simp [eq,h i eq]

def indicator (S : Set V) (v : V) : ℚ := if v ∈ S then 1 else 0

theorem gradient_cut (S : Set V) (e : E) :
    R.gradient (indicator S) e ≠ 0 ↔ e ∈ G.cut S := by
  rw [G.sides (R.endpoints e).symm]
  change indicator S (R.first e) - indicator S (R.last e) ≠ 0 ↔ _
  by_cases a : R.first e ∈ S <;> by_cases b : R.last e ∈ S <;> simp [indicator,a,b]

theorem unit_bridge {e : E} (h : G.Bridge e) : R.unitClass e = 0 := by
  obtain ⟨S,m⟩ := G.bridge_cut h
  let d := R.gradient (indicator S) e
  have nz : d ≠ 0 := (R.gradient_cut S e).mpr (m.symm ▸ mem_singleton e)
  have all : d • Pi.single e (1 : ℚ) = R.gradient (indicator S) := by
    funext i
    by_cases eq : i = e
    · subst i
      simp [d]
    have z : R.gradient (indicator S) i = 0 :=
      not_not.mp (mt (R.gradient_cut S i).mp (by rwa [m,mem_singleton_iff]))
    simp [z,eq]
  have a : d • R.unitClass e = 0 := by
    rw [unitClass,← map_smul,all,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact ⟨_,rfl⟩
  exact (smul_eq_zero.mp a).resolve_left nz

variable [Finite V] [Finite E]

theorem incident_difference (e : E) (U W : R.Face) (u : e ∈ R.boundary U)
    (w : e ∈ R.boundary W) :
    ∃ k : ℤ, R.faceIndex U - R.faceIndex W = (k : ℚ) • R.unitClass e := by
  have a := R.in_parent e U U.anchor_mem
  have b := R.in_parent e W W.anchor_mem
  rw [(R.boundary_iff e U).mp u] at a
  rw [(R.boundary_iff e W).mp w] at b
  have l := same_region (R.others_compact e).isClosed (R.merged e) a b
  have c := ((R.charge_lift U.anchor_out).div (R.charge_lift W.anchor_out)).erase e
  obtain ⟨p,h⟩ := c.exact_of_log l
  rw [faceIndex,faceIndex,index,index,← R.class_sub]
  exact R.class_off_edge e _ p (fun i n => h ⟨i,n⟩)

def exterior : R.Face := R.exterior_unique.exists.choose

theorem exterior_spec : R.ExteriorFace R.exterior := R.exterior_unique.exists.choose_spec

def facePotential (f : R.Face → ℚ) : R.EdgeClasses →ₗ[ℚ] ℚ :=
  R.faceBasis.constr ℚ fun i => f i.val - f R.exterior

theorem evaluate_index (f : R.Face → ℚ) (U : R.Face) :
    R.facePotential f (R.faceIndex U) = f U - f R.exterior := by
  by_cases h : R.InteriorFace U
  · exact (congrArg (R.facePotential f) (R.face_basis_apply ⟨U,h⟩).symm).trans
      (R.faceBasis.constr_basis ℚ _ _)
  have m : U = R.exterior := R.exterior_unique.unique h R.exterior_spec
  rw [R.exterior_zero U h,map_zero,m,sub_self]

theorem index_injective : Function.Injective R.faceIndex := by
  intro U W he
  have h := congrArg (R.facePotential (Pi.single U 1)) he
  rw [R.evaluate_index,R.evaluate_index,sub_left_inj] at h
  by_contra n
  simp [Ne.symm n] at h

theorem sides_scale (e : E) : ∃ d : ℚ, d ≠ 0 ∧
    R.faceIndex (R.firstFace e) - R.faceIndex (R.secondFace e) = d • R.unitClass e := by
  by_cases b : G.Bridge e
  · exact ⟨1,one_ne_zero,by rw [R.unit_bridge b,(R.same_face _).mpr b,sub_self,smul_zero]⟩
  obtain ⟨d,hd⟩ := R.incident_difference e _ _ (R.first_mem e) (R.second_mem e)
  refine ⟨d,fun n => b ((R.same_face e).mp (R.index_injective (sub_eq_zero.mp ?_))),hd⟩
  rw [hd,n,zero_smul]

theorem potential_zero_iff (f : R.Face → ℚ) (e : E) :
    R.facePotential f (R.unitClass e) = 0 ↔ f (R.firstFace e) = f (R.secondFace e) := by
  obtain ⟨d,n,k⟩ := R.sides_scale e
  have h := congrArg (R.facePotential f) k
  rw [map_sub,R.evaluate_index,R.evaluate_index,map_smul,smul_eq_mul] at h
  rw [← mul_eq_zero_iff_left n,← h,sub_eq_zero,sub_left_inj]

end
end Xu.UGraph.Representation
