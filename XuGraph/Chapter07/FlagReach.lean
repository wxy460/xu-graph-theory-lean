import XuGraph.Chapter07.FlagSeeds

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace Flags
open Sum
variable {R : V → W → Prop}

def Through (R : V → W → Prop) (x y : V) := ∃ z, Near R x z ∧ Near R y z

instance [DecidableRel R] [Fintype W] : DecidableRel (Near R) :=
  fun _ _ => by unfold Near;infer_instance

instance [DecidableRel R] [Fintype W] [Fintype V] : DecidableRel (Through R) :=
  fun _ _ => by unfold Through;infer_instance

theorem near_congr {S : E → F → Prop} (p : V ≃ E) (q : W ≃ F)
    (f : ∀ x y, R x y ↔ S (p x) (q y)) (x y : V) :
    Near R x y ↔ Near S (p x) (p y) := by
  constructor
  · rintro ⟨w,i,j⟩
    exact ⟨q w,(f x w).mp i,(f y w).mp j⟩
  rintro ⟨w,i,j⟩
  obtain ⟨u,rfl⟩ := q.surjective w
  exact ⟨u,(f x u).mpr i,(f y u).mpr j⟩

theorem through_congr (p : G.pointGroup) (x y : V) :
    Through G.Adj x y ↔ Through G.Adj (p.val x) (p.val y) :=
  near_congr p.val p.val (near_congr p.val p.val p.property) x y

variable [Nonempty V]

theorem near_left (R : V → W → Prop) (x y : V) :
    Near (diagram R).Adj (inl x) (inl y) ↔ Near R x y := by
  simp [Near,Sum.exists,ll,lr]

theorem near_right (R : V → W → Prop) (x y : W) :
    Near (diagram R).Adj (inr x) (inr y) ↔ Near (flip R) x y := by
  simp [Near,Sum.exists,rr,rl,flip]

theorem no_cross (R : V → W → Prop) (x : V) (y : W) :
    ¬Near (diagram R).Adj (inl x) (inr y) := by
  simp [Near,Sum.exists,rr,ll]

theorem not_cross (R : V → W → Prop) (x : V) (y : W) :
    ¬Near (diagram R).Adj (inr y) (inl x) := by
  rintro ⟨t,h,g⟩;exact no_cross R x y ⟨t,g,h⟩

variable [Fintype V] [Fintype W] [DecidableRel R]

theorem four_left (x : V) :
    countRow (Through (diagram R).Adj) (inl x) = #{y | Through R x y} := by
  rw [countRow,card_filter,card_filter,Fintype.sum_sum_type]
  simp [Through,Sum.exists,no_cross,not_cross,near_left]
  rw [card_filter]
  exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl

scoped instance flipDecidable {A B : Type*} {S : A → B → Prop} [DecidableRel S] :
    DecidableRel (flip S) := fun b a => inferInstanceAs (Decidable (S a b))

theorem four_right (y : W) :
    countRow (Through (diagram R).Adj) (inr y) = #{x | Through (flip R) y x} := by
  rw [countRow,card_filter,card_filter,Fintype.sum_sum_type]
  simp [Through,Sum.exists,no_cross,not_cross,near_right]
  rw [card_filter]
  exact sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl

theorem four_equal (h : (diagram R).VertexTransitive) (x : V) (y : W) :
    #{z | Through R x z} = #{z | Through (flip R) y z} := by
  obtain ⟨p,e⟩ := h (inl x) (inr y)
  rw [← four_left,← four_right,← e]
  exact countRow_congr p.val (through_congr p) _

end Flags

end
end Xu
