import XuGraph.Chapter07.GrayLiftLedger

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


abbrev Away (o : V) := {x // x ≠ o}

def changeAt [Fintype V] (o : V) (p : ℕ) :
    Ledger V p →ₗ[ZMod p] (Away o → ZMod p) where
  toFun d u := ∑ v, d (v,u.val)
  map_add' := by intros;ext; simp [sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum]

def unit (o x : V) (p : ℕ) (u : Away o) : ZMod p :=
  if x = u.val then 1 else 0

theorem zero_unit (o : V) (p : ℕ) : unit o o p = 0 := by
  ext u
  simp [unit,Ne.symm u.property]

variable [Fintype V]

theorem of_step (p : ℕ) (o x y : V) :
    changeAt o p (step p x y) = unit o y p - unit o x p := by
  ext u
  change (∑ v, step p x y (v,u.val)) = _
  simp only [step,Prod.mk.injEq,ite_and,sum_sub_distrib,sum_ite_eq,mem_univ,if_true,
    Pi.sub_apply,unit]

theorem balance {d : Ledger V p} (h : here F o x d) : changeAt o p d = unit o x p := by
  have act (v : State V p) (i : ReflTransGen (follow F p) (o,0) v) :
      changeAt o p v.2 = unit o v.1 p := by
    induction i with
    | refl => exact (map_zero _).trans (zero_unit _ _).symm
    | tail _ t ih => rw [t.2,map_add,ih,of_step,add_sub_cancel]
  exact act _ h

def send (o : V) (t : V → Ledger V p) : (Away o → ZMod p) →ₗ[ZMod p] Ledger V p where
  toFun u := ∑ x : Away o, u x • t x.val
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,mul_smul]

variable {t : V → Ledger V p}

theorem send_unit (i : t o = 0) (x : V) : send o t (unit o x p) = t x := by
  change (∑ u : Away o, unit o x p u • t u.val) = t x
  by_cases h : x = o
  · subst x; simp [zero_unit,i]
  let a : Away o := ⟨x,h⟩
  have d (u : Away o) : x = u.val ↔ a = u := ⟨fun k => Subtype.ext k,fun k => congrArg Subtype.val k⟩
  simp [unit,d,ite_smul,a]

theorem right_inverse (b : ∀ x, here F o x (t x)) (f : Away o → ZMod p) :
    changeAt o p (send o t f) = f := by
  change changeAt o p (∑ x : Away o, f x • t x.val) = f
  ext v
  have d (u : Away o) : u.val = v.val ↔ u = v := Subtype.ext_iff.symm
  simp [map_sum,balance (b _),sum_apply,unit,d]

theorem send_mem [NeZero p] (b : ∀ x, here F o x (t x)) (f : Away o → ZMod p) :
    send o t f ∈ span F p := (span F p).sum_mem fun x _ => scale (used (b x.val)) _

end Lift

end Flags.Cubic

end
end Xu
