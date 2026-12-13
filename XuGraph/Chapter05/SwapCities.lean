import XuGraph.Chapter05.TwoOpt
import XuGraph.Chapter05.Cities
import XuGraph.Chapter05.Exercise551

namespace Xu.Salesman

namespace TwoOpt

theorem exchange {V W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {d : V → V → W} (sym : ∀ a b, d a b = d b a)
    (x y i j : V) (A B C : List V) :
    via d x (A ++ j :: (B.reverse ++ i :: C)) y < via d x (A ++ i :: (B ++ j :: C)) y ↔
      d (A.getLastD x) j + d i (C.headD y) < d (A.getLastD x) i + d j (C.headD y) := by
  induction A generalizing x with
  | cons a A ih =>
    rw [List.cons_append,List.cons_append,via,via,add_lt_add_iff_left,List.getLastD_cons]
    exact ih a
  | nil =>
    simp only [List.nil_append,via,split,reverse_via sym,List.getLastD_nil]
    cases C with
    | nil =>
      rw [via,via,List.headD_nil,add_left_comm (d x j),add_left_comm (d x i),add_lt_add_iff_left]
    | cons c C =>
      rw [via,via,List.headD_cons,add_left_comm (d x j),add_left_comm (d x i),
        add_lt_add_iff_left,← add_assoc,← add_assoc,add_lt_add_iff_right]

theorem exchange_move {V W : Type*} [AddCommMonoid W] [LinearOrder W]
    [IsOrderedCancelAddMonoid W] {d : V → V → W} (sym : ∀ a b, d a b = d b a)
    (x i j : V) (A B C : List V) :
    Improve d x (A ++ i :: (B ++ j :: C)) (A ++ j :: (B.reverse ++ i :: C)) ↔
      d (A.getLastD x) j + d i (C.headD x) < d (A.getLastD x) i + d j (C.headD x) := by
  have h : A ++ j :: (B.reverse ++ i :: C) ∈ candidates (A ++ i :: (B ++ j :: C)) := by
    refine candidate_iff.mpr ⟨A,i :: (B ++ [j]),C,by simp,by simp⟩
  exact (and_iff_right h).trans (exchange sym _ _ _ _ _ _ _)

end TwoOpt

namespace Cities

def start : List I := [1,2,3,4,5]
def turns := TwoOpt.run distance 0 start

set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

theorem run_steps : turns = [start,[3,2,1,4,5],order,optimal] := by decide +kernel

theorem lengths : turns.map (fun l => via distance 0 l 0) = [237,210,193,192] := by
  rw [run_steps]
  decide +kernel

theorem exchange_solution : turns.IsChain (TwoOpt.Improve distance 0) ∧
    TwoOpt.Stable distance 0 optimal ∧ BestTour distance 0 optimal := by
  refine ⟨TwoOpt.steps _ _ _ _,fun r m => ?_,exact_tour.1⟩
  have t := (TwoOpt.perm m).cons 0
  exact exact_tour.1.2 0 r ⟨t.nodup_iff.mpr exact_tour.1.1.1,
    fun v => t.mem_iff.mpr (exact_tour.1.1.2 v)⟩

end Cities

namespace Exercise551

theorem stable_not_best : TwoOpt.Stable distance 0 order ∧ ¬ BestTour distance 0 order := by
  refine ⟨TwoOpt.none_iff.mp (by decide +kernel),fun b => ?_⟩
  have z := b.2 _ _ exact_tour.1.1
  rw [result.2,exact_tour.2] at z
  omega

end Exercise551
end Xu.Salesman
