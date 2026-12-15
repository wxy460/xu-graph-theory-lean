import XuGraph.Chapter07.CliqueDartLines

namespace Xu
open Finset Cayley
open scoped Classical
noncomputable section

namespace Replacement
namespace Double

variable {V W : Type} {E F : Type*} {G : UGraph V E} {H : UGraph W F}
  {x y z : V} {B : Type} [Group B] {m n : ℕ}

def Sharp (π : B →* Equiv.Perm V) : Prop :=
  ∀ {x y u v : V}, x ≠ y → u ≠ v → ∃! b, π b x = u ∧ π b y = v

variable [Fintype V] (big : 4 ≤ Fintype.card V)

def pick (x : V) : Dart V :=
  ⟨x,(fourth big x x x).choose,(fourth big x x x).choose_spec.1.symm⟩

def vertex (f : Symm V) (x : V) := (f.val (pick big x)).base

theorem base (f : Symm V) (p : Dart V) : vertex big f p.base = (f.val p).base :=
  (same_base big f _ _).mpr rfl

theorem tip (f : Symm V) (p : Dart V) : vertex big f p.tip = (f.val p).tip :=
  (base big f (turn p)).trans (congrArg Dart.base (sends_turn big f p))

theorem composite (f g : Symm V) (x : V) :
    vertex big f (vertex big g x) = vertex big (f*g) x :=
  base big f (g.val (pick big x))

def projectedGroup : Symm V →* Equiv.Perm V where
  toFun f :=
    { toFun := vertex big f
      invFun := vertex big f⁻¹
      left_inv := fun x => by rw [composite,inv_mul_cancel]; rfl
      right_inv := fun x => by rw [composite,mul_inv_cancel]; rfl }
  map_one' := by ext; rfl
  map_mul' f g := Equiv.ext fun x => (composite big f g x).symm

theorem project_action (m : Model (joined (V := V)) B) :
    Sharp ((projectedGroup big).comp m.act) := by
  intro x y u v xy uv
  let p : Dart V := ⟨x,y,xy⟩
  let q : Dart V := ⟨u,v,uv⟩
  have e (b : B) : vertex big (m.act b) x = u ∧ vertex big (m.act b) y = v ↔
      m.fromVertex p b = q := by
    change vertex big (m.act b) p.base = q.base ∧ vertex big (m.act b) p.tip = q.tip ↔ _
    rw [base,tip,m.fromVertex_apply,Dart.ext_iff]
  obtain ⟨b,r⟩ := (m.fromVertex p).surjective q
  exact ⟨b,(e b).mpr r,fun a h => (m.fromVertex p).injective (((e a).mp h).trans r.symm)⟩

end Double

end Replacement

end
end Xu
