import XuGraph.Chapter06.Tait
import XuGraph.Chapter03.WheelDual
import XuGraph.Chapter06.ColorFigures

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

theorem Iso.coloring_iff {H : UGraph W F} (i : G.Iso H) :
    G.Colorable k ↔ H.Colorable k :=
  ⟨fun h => h.pull i.vertex.symm fun x y a => (i.adj _ _).mpr (by simpa using a),
    fun h => h.pull i.vertex fun x y => (i.adj x y).mp⟩

theorem Iso.same_chi {H : UGraph W F} (i : G.Iso H) : G.chi = H.chi :=
  congrArg sInf (Set.ext fun _ => i.coloring_iff)

theorem apex_paint (s : G.Simple) : G.apex.Colorable (k+1) ↔ G.Colorable k := by
  constructor
  · rintro ⟨c,p⟩
    let g (x : V) : {i : Fin (k+1) // i ≠ c none} :=
      ⟨c (some x),(p none _ (G.apex_link x)).symm⟩
    refine ⟨fun x => (finSuccAboveEquiv (c none)).symm (g x),fun x y a e => ?_⟩
    exact p _ _ ((G.apex_adj x y).mpr a)
      (congrArg Subtype.val ((finSuccAboveEquiv (c none)).symm.injective e))
  rintro ⟨c,p⟩
  refine ⟨fun x => x.elim 0 (fun v => (c v).succ),?_⟩
  rintro (_|x) (_|y) a
  · exact ((show G.apex.Loopless from (apex_simple s).1).ne a rfl).elim
  · exact (Fin.succ_ne_zero _).symm
  · exact Fin.succ_ne_zero _
  exact fun e => p x y ((G.apex_adj x y).mp a) (Fin.succ_injective _ e)

theorem apex_chi (s : G.Simple) (h : G.HasChromaticNumber k) :
    G.apex.HasChromaticNumber (k+1) := by
  refine ⟨(apex_paint s).mpr h.1,fun {m} r => ?_⟩
  cases m with
  | zero => exact (lt_irrefl 0 (Colorable.positive r)).elim
  | succ m => exact Nat.succ_le_succ (h.2 ((apex_paint s).mp r))

theorem Representation.SelfDual.chi [Finite V] [Finite E] {R : G.PlaneGraph} (h : R.SelfDual)
    (l : G.Loopless) : R.faceChi = G.chi := by
  obtain ⟨i⟩ := h
  have b : R.dual.Loopless := (i.coloring_iff.mp l.chi_spec.1).loopless
  exact (R.bridgeless_chi (fun e a => b e ((R.dual_loop e).mpr a))).trans i.same_chi.symm

namespace Wheel

theorem face_formula (n : ℕ) (R : (wheel n).PlaneGraph) :
    R.faceChi = if Odd (n+3) then 4 else 3 := by
  rw [(self_dual n R).chi (simple n).1]
  split
  next o => exact (apex_chi (simple_rim n) ((polygon_chi n).1 o)).unique
  next o => exact (apex_chi (simple_rim n) ((polygon_chi n).2
    (Nat.not_odd_iff_even.mp o))).unique

theorem figure613 (P : (wheel 0).PlaneGraph) (Q : (wheel 2).PlaneGraph) :
    P.faceChi = 4 ∧ Q.faceChi = 4 := by
  rw [face_formula,face_formula]
  norm_num [Nat.odd_iff]

theorem first_complete : (wheel 0).Complete := by
  refine ⟨simple 0,?_⟩
  unfold Adj
  decide +kernel

end Wheel

end

end Xu.UGraph
