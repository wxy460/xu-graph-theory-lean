import XuGraph.Chapter03.DualDrawing
import XuGraph.Chapter06.FiveColor

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

namespace Representation

variable (R : G.PlaneGraph) [Finite V] [Finite E]

def FaceColoring (k : ℕ) (c : R.Face → Fin k) :=
  ∀ U W, U ≠ W → ∀ e ∈ R.boundary U, e ∈ R.boundary W → c U ≠ c W

def FaceColorable (k : ℕ) := ∃ c, R.FaceColoring k c

def faceChi := sInf {k | R.FaceColorable k}

theorem common_edge (U W : R.Face) :
    R.dual.simpleCore.Adj U W ↔ U ≠ W ∧ ∃ e ∈ R.boundary U, e ∈ R.boundary W := by
  rw [simpleCore_adj,and_comm]
  refine and_congr_right fun n => ?_
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨a,b⟩ := (Sym2.mem_and_mem_iff n).mpr h
    exact ⟨e,(R.dual_inc e U).mp a,(R.dual_inc e W).mp b⟩
  rintro ⟨e,u,w⟩
  exact ⟨e,(Sym2.mem_and_mem_iff n).mp ⟨(R.dual_inc e U).mpr u,(R.dual_inc e W).mpr w⟩⟩

theorem face_proper (c : R.Face → Fin k) :
    R.FaceColoring k c ↔ R.dual.simpleCore.Proper k c := by
  constructor
  · intro h U W a
    obtain ⟨d,e,i,j⟩ := (R.common_edge U W).mp a
    exact h U W d e i j
  exact fun h U W d e i j => h U W ((R.common_edge U W).mpr ⟨d,e,i,j⟩)

theorem face_colorable : R.FaceColorable k ↔ R.dual.simpleCore.Colorable k :=
  exists_congr (R.face_proper (k := k))

theorem face_chi : R.faceChi = R.dual.simpleCore.chi :=
  congrArg sInf (Set.ext fun _ => R.face_colorable)

theorem face_le : R.faceChi ≤ k ↔ R.FaceColorable k := by
  letI := R.faces_finite
  rw [R.face_chi,R.face_colorable]
  exact (show R.dual.simpleCore.Loopless from R.dual.simpleCore_simple.1).chi_le

theorem face_pos : 0 < R.faceChi :=
  (R.face_colorable.mp (R.face_le.mp le_rfl)).positive

theorem bridgeless_chi (h : ∀ e, ¬G.Bridge e) : R.faceChi = R.dual.chi := by
  have l : R.dual.Loopless := fun e t => h e ((R.dual_loop e).mp t)
  rw [R.face_chi]
  unfold chi
  refine congrArg sInf (Set.ext fun _ => ?_)
  exact ⟨fun a => Colorable.pull a id (fun _ _ t => (simpleCore_adj _ _ _).mpr ⟨t,l.ne t⟩),
    fun a => Colorable.pull a id (fun _ _ t => ((simpleCore_adj _ _ _).mp t).1)⟩

theorem bridge_exception (h : G.Bridge e) :
    (∀ k, ¬R.dual.Colorable k) ∧ R.dual.chi = 0 ∧ R.faceChi ≠ R.dual.chi := by
  have v (k) : ¬R.dual.Colorable k := fun a => a.loopless e ((R.dual_loop e).mpr h)
  have z : R.dual.chi = 0 := by simp [chi,v]
  exact ⟨v,z,z.symm ▸ R.face_pos.ne'⟩

theorem face_five : R.faceChi ≤ 5 := by
  letI := R.faces_finite
  rw [R.face_chi]
  exact (R.dual.simpleCore_minor.planar R.dual_planar).chi_le_five R.dual.simpleCore_simple.1

end Representation

end

end Xu.UGraph
