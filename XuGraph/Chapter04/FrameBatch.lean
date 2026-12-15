import XuGraph.Chapter04.FrameMoment
import XuGraph.Chapter04.FrameTest

namespace Xu.Tiling.Frame
open Packed

variable {n m a b c k w v : ℕ} {T : List Piece}

theorem code_eq_ratio (w v i : ℕ) (F : Fin n → Piece) :
    code (rectangleAt w v i F) = ratio w v (List.ofFn F) i := by
  have l : (List.ofFn F).foldr (fun t z => weightAt w v i t + z) 0 =
      ((List.ofFn F).map (weightAt w v i)).sum := by
    rw [List.sum_eq_foldr,List.foldr_map]
  rw [ratio,l,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,weightAt,fastSlot_eq]
  rfl

def Batch (n m a b : ℕ) := ∃ f : Fin m → Template n,
  (∀ j, (f j).Good ∧ (f j).width ≠ (f j).height ∧ a ≤ code (f j) ∧ code (f j) < b) ∧
    Function.Injective (code ∘ f)

theorem batch_of_check (ok : checkFrame n m a b w v T) (sz : n ≤ 100) : Batch n m a b := by
  simp only [checkFrame,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨rfl,s⟩,ne⟩,u⟩ := ok
  have r : List.ofFn (fun i : Fin m => code (rectangleAt w v i T.get)) =
      (List.range m).map (ratio w v T) := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [code_eq_ratio]
  rw [← r] at u
  obtain ⟨g,d⟩ := increasing_bounds u
  refine ⟨fun j => rectangleAt w v j T.get,?_,List.nodup_ofFn.mp d⟩
  intro j
  refine ⟨screened_good sz (by simpa using s) j.isLt,?_,g _ (List.mem_ofFn.mpr ⟨j,rfl⟩)⟩
  simp only [screened,Bool.and_eq_true] at s
  obtain ⟨⟨⟨⟨⟨⟨wf,_⟩,vf,_⟩,_⟩,_⟩,_⟩,_⟩ := s
  exact (eqv_correct (small_of_fits wf) (small_of_fits vf) j.isLt).absent ne

theorem Batch.join (u : Batch n m a b) (v : Batch n k b c)
    (ha : a ≤ b) (hb : b ≤ c) : Batch n (m+k) a c := by
  obtain ⟨f,r,i⟩ := u
  obtain ⟨g,s,j⟩ := v
  refine ⟨Fin.append f g,?_,?_⟩
  · intro z
    refine Fin.addCases (m := m) (n := k) ?_ ?_ z
    · intro x
      rw [Fin.append_left]
      obtain ⟨h,p,q,d⟩ := r x
      exact ⟨h,p,q,d.trans_le hb⟩
    · intro x
      rw [Fin.append_right]
      obtain ⟨h,p,q,d⟩ := s x
      exact ⟨h,p,ha.trans q,d⟩
  · intro z z'
    induction z using Fin.addCases <;> induction z' using Fin.addCases <;>
      simp only [Function.comp_apply,Fin.append_left,Fin.append_right]
    · intro e
      exact congrArg _ (i e)
    · rename_i x y
      intro e
      exact ((r x).2.2.2.not_ge (e ▸ (s y).2.2.1)).elim
    · rename_i x y
      intro e
      exact ((r y).2.2.2.not_ge (e ▸ (s x).2.2.1)).elim
    · intro e
      exact congrArg _ (j e)

def AtLeast (n m : ℕ) :=
  ∃ f : Fin m → Squared (Fin n), (∀ i, (f i).Perfect ∧ (f i).Simple ∧ ¬ (f i).IsSquare) ∧
    (∀ i j, (f i).Similar (f j) → i = j)

theorem Batch.atLeast (u : Batch n m a b) (lo : 2 ≤ n) : AtLeast n m := by
  obtain ⟨f,h,r⟩ := u
  refine ⟨fun i => (f i).rectangle (h i).1 lo,?_,?_⟩
  · intro i
    obtain ⟨p,s⟩ := Template.certified (h i).1 lo
    refine ⟨p,s,fun e => (h i).2.1 ?_⟩
    change ((f i).width : ℝ) = ((f i).height : ℝ) at e
    exact_mod_cast e
  · intro i j e
    apply r
    have valid (i : Fin m) : Valid (f i) := ⟨(h i).1.1,(h i).1.2.1⟩
    simp only [Function.comp_apply]
    rw [code_index _ (valid i) lo,code_index _ (valid j) lo]
    exact index_similar e

end Xu.Tiling.Frame
