import XuGraph.Chapter07.GrayLiftWalk
import Mathlib.GroupTheory.PGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}

namespace Lift
variable {o : V}


abbrev Deck (F : V → V → Prop) (o : V) (p : ℕ) := above (joins F o p) base

theorem same_base (g : Deck F o p) (a : Vertex F o p) : base (g.val.val a) = base a :=
  g.property a

theorem offset (s : Symmetric F) (g : Deck F o p) (a b : Vertex F o p) :
    tag (g.val.val b) - tag b = tag (g.val.val a) - tag a := by
  induction connected s a b with
  | refl => rfl
  | tail _ e ih =>
    rw [((link _ _).mp ((g.val.property _ _).mp e)).2,((link _ _).mp e).2,
      same_base,same_base,add_sub_add_right_eq_sub,ih]

theorem free (s : Symmetric F) (a : Vertex F o p) :
    Function.Injective (fun g : Deck F o p => g.val.val a) := by
  intro g f h
  change g.val.val a = f.val.val a at h
  refine Subtype.ext (Subtype.ext (Equiv.ext (fun b => ext ((same_base g b).trans
    (same_base f b).symm) ?_)))
  exact sub_left_inj.mp ((offset s g a b).trans (by rw [h,offset s f a b]))

theorem tag_pow (s : Symmetric F) (g : Deck F o p) (a : Vertex F o p) (m : ℕ) :
    tag ((g^m).val.val a) = tag a + m • (tag (g.val.val a) - tag a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have b := offset s g a ((g^m).val.val a)
    rw [pow_succ',succ_nsmul,← add_assoc,← ih,← b,add_sub_cancel]
    rfl

theorem isP (s : Symmetric F) (o : V) (p : ℕ) : IsPGroup p (Deck F o p) := by
  intro g
  refine ⟨1,?_⟩
  rw [pow_one]
  let a := root F o p
  apply free s a
  change (g^p).val.val a = a
  refine ext (same_base _ _) ?_
  rw [tag_pow s]
  have t (v : Ledger V p) : p • v = 0 := by
    ext e
    simp [Pi.smul_apply,nsmul_eq_mul]
  rw [t,add_zero]

end Lift

end Flags.Cubic

end
end Xu
