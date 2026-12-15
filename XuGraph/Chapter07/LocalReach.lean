import XuGraph.Chapter07.PointOrbits

namespace Xu
open Finset
noncomputable section

namespace LocalReach
variable {V : Type*} {R : V → V → Prop} {N : V → List V}
  (hn : ∀ x y, y ∈ N x ↔ R x y)

def collect (N : V → List V) : ℕ → V → List V
  | 0,x => [x]
  | k+1,x => x :: (N x).flatMap (collect N k)

include hn in
theorem step (k : ℕ) (x y : V) :
    y ∈ collect N (k+1) x ↔ y = x ∨ ∃ z, R x z ∧ y ∈ collect N k z := by
  simp only [collect,List.mem_cons,List.mem_flatMap,hn]

include hn in
theorem preserved (p : relGroup R) (k : ℕ) (x y : V) :
    p.val y ∈ collect N k (p.val x) ↔ y ∈ collect N k x := by
  induction k generalizing x with
  | zero => simp [collect]
  | succ k ih =>
    rw [step hn,step hn,p.val.apply_eq_iff_eq]
    apply or_congr_right
    constructor
    · rintro ⟨w,e,h⟩
      obtain ⟨z,rfl⟩ := p.val.surjective w
      exact ⟨z,(p.property _ _).mpr e,(ih _).mp h⟩
    rintro ⟨z,e,h⟩
    exact ⟨p.val z,(p.property _ _).mp e,(ih _).mpr h⟩

variable [DecidableEq V]

include hn in
theorem size (k : ℕ) {x y : V} (s : PointSimilar R x y) :
    (collect N k x).toFinset.card = (collect N k y).toFinset.card := by
  obtain ⟨p,rfl⟩ := s
  refine card_bij (fun i _ => p.val i) ?_ (fun _ _ _ _ h => p.val.injective h) ?_
  · intro i h
    exact List.mem_toFinset.mpr ((preserved hn p _ _ _).mpr (List.mem_toFinset.mp h))
  intro j h
  obtain ⟨i,rfl⟩ := p.val.surjective j
  exact ⟨i,List.mem_toFinset.mpr ((preserved hn p _ _ _).mp (List.mem_toFinset.mp h)),rfl⟩

end LocalReach

end
end Xu
