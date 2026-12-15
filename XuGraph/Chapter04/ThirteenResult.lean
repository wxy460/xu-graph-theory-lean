import XuGraph.Chapter04.ThirteenRuns
import XuGraph.Chapter04.ThirteenPairs
import XuGraph.Chapter04.ThirteenValid
import XuGraph.Chapter04.ThirteenSigns
import XuGraph.Chapter04.MotionCounts

namespace Xu.Tiling
open LevelSearch Template Frame

namespace Thirteen

def strict {I : Type} [Fintype I] (R : Squared I) :=
  ∀ i, (R.tile i).side < R.width ∧ (R.tile i).side < R.height

def cut (i : Fin 213) : Fin 217 := ⟨i.val,by omega⟩

theorem cut_range (i : Fin 217) (a : i.val < 213) : ∃ j, cut j = i :=
  ⟨⟨i.val,a⟩,rfl⟩

theorem forced {I : Type} [Fintype I] {R : Squared I} (p : R.Simple) (k : R.order = 13) :
    strict R := by
  intro i
  have l : 3 ≤ R.order := by omega
  exact ⟨Squared.side_lt_of_simple p (by omega) i,
    Squared.side_lt_of_simple (R := R.swap) (R.swap_simple p) (show 3 ≤ R.swap.order from l) i⟩

noncomputable def form (i : Fin 217) := figure (examples i) (correct i) (by decide)

theorem perfect (i : Fin 217) : (form i).Perfect :=
  figure_perfect _ (correct i) _

theorem interior (i : Fin 217) : strict (form i) := by
  intro j
  change (((examples i).piece j).s : ℝ) < (examples i).width ∧
    (((examples i).piece j).s : ℝ) < (examples i).height
  exact_mod_cast all_short i j

theorem signatures (i : Fin 217) : code (examples i) = index (form i) :=
  code_index _ (correct i) _

theorem apart (i j : Fin 217) (h : (form i).Similar (form j)) : i = j := by
  apply different
  simp only [Function.comp_apply,signatures,index_similar h]

theorem simple_iff (i : Fin 217) : (form i).Simple ↔ i.val < 213 :=
  (grid_iff_boxes _ _ _ (by decide) (correct i).1).trans (certified_at i).2

theorem vertical {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 13)
    (t : ∀ i, (R.tile i).side < R.width) : ∃ b, kept b ∧ ∃ d, R.Projection b d :=
  Squared.project_two p k t (fun i lo hi => found i lo (by omega))

theorem not_square {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect)
    (k : R.order = 13) : ¬ R.IsSquare := by
  intro f
  obtain ⟨b,t,d,h⟩ := vertical p k (Squared.side_lt_of_square f)
  have w : d * b.width = d * b.height := h.wide.symm.trans (f.trans h.high)
  exact kept_unequal t (by exact_mod_cast mul_left_cancel₀ h.positive.ne' w)

theorem exhaust {I : Type} [Fintype I] {R : Squared I} (p : R.Perfect) (k : R.order = 13)
    (l : strict R) : ∃ i, R.Similar (form i) := by
  obtain ⟨a,av,d,h⟩ := vertical p k (fun i => (l i).1)
  obtain ⟨b,bv,e,g⟩ := vertical (R := R.swap) p k (fun i => (l i).2)
  obtain ⟨i,_,u,v⟩ := both av bv (h.compatible g)
  have r : pool i ∈ bins := by
    unfold pool at u ⊢
    cases s : bins[i]? with
    | none => rw [s] at u; contradiction
    | some z => exact List.mem_of_getElem? s
  exact locate_figure p k correct (by decide) (full.1 _ r) u v h g

theorem with_terminals : Squared.Count 13 217 (fun R => R.Perfect ∧ strict R) :=
  ⟨form,fun i => ⟨perfect i,interior i⟩,apart,
    fun _ p => exhaust p.1 (by simp [Squared.order]) p.2⟩

theorem count : Squared.Count 13 213 (fun R => R.Perfect ∧ R.Simple) := by
  refine ⟨fun i => form (cut i),fun i => ⟨perfect _,(simple_iff _).2 i.isLt⟩,?_,?_⟩
  · intro i j h
    exact Fin.ext (congrArg (fun z : Fin 217 => z.val) (apart (cut i) (cut j) h))
  intro R s
  have k : R.order = 13 := by simp [Squared.order]
  obtain ⟨i,h⟩ := exhaust s.1 k (forced s.2 k)
  have u := (simple_iff i).1 (h.simple_iff.mp s.2)
  obtain ⟨j,rfl⟩ := cut_range i u
  exact ⟨j,h⟩

theorem twins_not_similar :
    (form 4).Simple ∧ (form 5).Simple ∧ ¬ (form 4).Similar (form 5) :=
  ⟨(simple_iff _).2 (by decide),(simple_iff _).2 (by decide),
    fun h => (by decide : (4 : Fin 217) ≠ 5) (apart _ _ h)⟩

def last (i : Fin 4) : Fin 217 := ⟨i.val + 213,by omega⟩

theorem compound_iff (i : Fin 217) : (form i).Compound ↔ 213 ≤ i.val := by
  have h := simple_iff i
  unfold Squared.Simple at h
  rw [← not_lt,← h,not_not]

theorem compound_count : Squared.Count 13 4 (fun R => R.Perfect ∧ strict R ∧ R.Compound) := by
  refine ⟨fun i => form (last i),fun i =>
    ⟨perfect _,interior _,(compound_iff _).2 (by simp [last])⟩,?_,?_⟩
  · intro i j h
    have eq := congrArg Fin.val (apart (last i) (last j) h)
    exact Fin.ext (Nat.add_right_cancel eq)
  intro R h
  obtain ⟨i,u⟩ := exhaust h.1 (by simp [Squared.order]) h.2.1
  have c : (form i).Compound := by
    by_contra e
    exact u.simple_iff.mpr e h.2.2
  have v := (compound_iff i).mp c
  let j : Fin 4 := ⟨i.val-213,by omega⟩
  have eq : last j = i := Fin.ext (Nat.sub_add_cancel v)
  exact ⟨j,by change R.Similar (form (last j)); rw [eq]; exact u⟩

end Thirteen
namespace Squared

theorem fourteen {I : Type} [Fintype I] {R : Squared I} (h : R.IsSquare) (p : R.Perfect) :
    14 ≤ R.order := by
  have l := thirteen h p
  have a : R.order ≠ 13 := fun u => Thirteen.not_square p u h
  omega

theorem first_five : ∀ q ∈ table42.take 5,
    Count q.1 q.2 (fun R => R.Perfect ∧ R.Simple) := by
  intro q h
  change q ∈ [(9,2),(10,6),(11,22),(12,67),(13,213)] at h
  have a : q ∈ [(9,2),(10,6),(11,22),(12,67)] ∨ q = (13,213) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    tauto
  rcases a with a | rfl
  · exact first_four q a
  · exact Thirteen.count

end Squared
end Xu.Tiling
