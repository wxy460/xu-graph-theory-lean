import XuGraph.Chapter03.LogBranches

namespace Xu
open Set PlaneLog
open Complex (exp log)
noncomputable section

namespace PlaneLog

def chooseSide (h l r : ℂ → ℂ) (z : ℂ) := if 0 ≤ (h z).re then r z else l z

theorem side_continuous {K S : Set ℂ} {h l r : ℂ → ℂ} (c : Continuous h)
    (s : IsCompact S) (sub : S ⊆ K)
    (a : ContinuousOn l (K ∩ {z | (h z).re ≤ 0}))
    (b : ContinuousOn r (K ∩ {z | 0 ≤ (h z).re}))
    (e : ∀ z ∈ S, (h z).re = 0 → r z = l z) : ContinuousOn (chooseSide h l r) S := by
  let L := {z | (h z).re ≤ 0}
  let U := {z | 0 ≤ (h z).re}
  have p : S ∩ L ∪ S ∩ U = S := by
    ext x
    exact ⟨fun m => m.elim And.left And.left,
      fun m => (le_total (h x).re 0).elim (fun y => Or.inl ⟨m,y⟩) (fun y => Or.inr ⟨m,y⟩)⟩
  have cl : IsClosed L := isClosed_le (Complex.continuous_re.comp c) continuous_const
  have cu : IsClosed U := isClosed_le continuous_const (Complex.continuous_re.comp c)
  rw [← p,continuousOn_union_iff_of_isClosed (s.isClosed.inter cl) (s.isClosed.inter cu)]
  constructor
  · apply (a.mono (inter_subset_inter sub (Subset.refl _))).congr
    intro z m
    unfold chooseSide
    split
    · next t => exact e z m.1 (le_antisymm m.2 t)
    rfl
  apply (b.mono (inter_subset_inter sub (Subset.refl _))).congr
  exact fun _ m => if_pos m.2

theorem section_disjoint {S T : Set ℂ} {h : ℂ → ℂ} (inj : Function.Injective h)
    (ne : ∀ z ∈ S ∩ T, (h z).re ≠ 0) : Disjoint (sectionAt h S) (sectionAt h T) := by
  apply Set.disjoint_image_image
  rintro x ⟨a,e⟩ y ⟨b,k⟩ q
  have g : x = y := inj (Complex.ext (e.trans k.symm) q)
  subst y
  exact ne x ⟨a,b⟩ e

end PlaneLog

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} (R : G.PlaneGraph) [Finite V] [Finite E]

theorem arc_logs {S T : Set ℂ} (s : IsCompact S) (t : IsCompact T)
    (cov : S ∪ T = R.carrier) {u v : ℂ} (ne : u ≠ v)
    (intersection : ∀ z ∈ S ∩ T, z = u ∨ z = v) :
    ∃ (f : ℂ → ℂ) (a : E → ℤ) (P Q : ℂ → ℂ), R.LogLift f a ∧ R.edgeClass a ∈ R.faceSpan ∧
    ContinuousOn P T ∧ ContinuousOn Q S ∧ (∀ z ∈ T, exp (P z) = f z) ∧
    (∀ z ∈ S, exp (Q z) = f z) ∧ Q u = P u ∧ Q v = P v + period := by
  let p := (u+v)/2
  let d := (u-v)⁻¹
  have nd : d ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ne)
  let h := fun z => (z-p) * d
  have c : Continuous h := by unfold h;fun_prop
  have inj : Function.Injective h := fun _ _ e => sub_left_inj.mp
    (mul_right_cancel₀ nd e)
  have a : h u = 1/2 := by
    have n := sub_ne_zero.mpr ne
    dsimp [h,p,d];field_simp;ring
  have b : h v = -(1/2) := by
    have n := sub_ne_zero.mpr ne
    dsimp [h,p,d];field_simp;ring
  have l : 0 ≤ (h u).re := by rw [a];norm_num
  have m : ¬0 ≤ (h v).re := by rw [b];norm_num
  have dis : Disjoint (sectionAt h S) (sectionAt h T) := by
    apply section_disjoint inj
    intro z hz
    rcases intersection z hz with rfl|rfl
    · rw [a];norm_num
    rw [b];norm_num
  have step (x) (g : x ∉ sectionAt h S ∪ sectionAt h T) : R.JumpData h (jump x) := by
    rw [← section_union,cov] at g
    exact R.slit_jump nd (fun _ => rfl) g
  obtain ⟨y,⟨f,i,L,B,w,j,cL,cB,ex,diff⟩,high,low⟩ :=
    separate_heights (section_compact c s) (section_compact c t) dis
      (R.JumpData h) (R.no_jump h) (fun _ _ r => r.add) (fun _ _ r => r.sub) step
  have st : S ⊆ R.carrier := cov ▸ subset_union_left
  have tt : T ⊆ R.carrier := cov ▸ subset_union_right
  refine ⟨f,i,chooseSide h L B,chooseSide h (fun z => L z + period) B,w,j,
    side_continuous c t tt cL cB ?_,side_continuous c s st (cL.add continuousOn_const) cB ?_,
    ?_,?_,by simp [chooseSide,l],by simp [chooseSide,m]⟩
  · intro z hz ez
    exact sub_eq_zero.mp ((diff z (tt hz) ez).trans (low _ ⟨z,⟨hz,ez⟩,rfl⟩))
  · intro z hz ez
    exact sub_eq_iff_eq_add'.mp ((diff z (st hz) ez).trans (high _ ⟨z,⟨hz,ez⟩,rfl⟩))
  · intro z hz
    unfold chooseSide
    split
    · exact (ex _ (tt hz)).2
    exact (ex _ (tt hz)).1
  intro z hz
  unfold chooseSide
  split
  · exact (ex _ (st hz)).2
  rw [Complex.exp_add,period,Complex.exp_two_pi_mul_I,mul_one]
  exact (ex _ (st hz)).1

end UGraph.Representation
end
end Xu
