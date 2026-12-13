import XuGraph.Chapter07.EdgeIsomorphism
import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Group.Subgroup.Ker

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

def relGroup (R : V → V → Prop) : Subgroup (Equiv.Perm V) where
  carrier := {p | ∀ x y, R x y ↔ R (p x) (p y)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := fun {p q} hp hq x y => (hq x y).trans (hp (q x) (q y))
  inv_mem' := fun {p} hp x y => by simpa using (hp (p.symm x) (p.symm y)).symm

theorem relGroup_mem {R : V → V → Prop} {p : Equiv.Perm V} :
    p ∈ relGroup R ↔ ∀ x y, R x y ↔ R (p x) (p y) := Iff.rfl

theorem relGroup_mul (R : V → V → Prop) (p q : relGroup R) (x : V) :
    ((p * q : relGroup R).val x) = p.val (q.val x) := rfl

theorem relGroup_congr {R S : V → V → Prop} (h : ∀ x y, R x y ↔ S x y) :
    relGroup R = relGroup S := by rw [show R = S from funext fun x => funext fun y => propext (h x y)]

theorem relGroup_conj {R : V → V → Prop} {S : W → W → Prop}
    (e : V ≃ W) (h : ∀ x y, R x y ↔ S (e x) (e y)) (p : Equiv.Perm V) :
    e.permCongr p ∈ relGroup S ↔ p ∈ relGroup R := by
  constructor
  · intro a x y
    exact (h x y).trans ((by simpa using (relGroup_mem.mp a (e x) (e y)) :
      S (e x) (e y) ↔ S (e (p x)) (e (p y))).trans (h _ _).symm)
  intro a x y
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  simpa using ((h u v).symm.trans ((a u v).trans (h _ _)))

def relGroupIso {R : V → V → Prop} {S : W → W → Prop}
    (e : V ≃ W) (h : ∀ x y, R x y ↔ S (e x) (e y)) :
    relGroup R ≃* relGroup S where
  toFun p := ⟨e.permCongr p.val,(relGroup_conj e h _).mpr p.property⟩
  invFun p := ⟨e.symm.permCongr p.val,(relGroup_conj e.symm (R := S) (S := R)
    (fun x y => by simpa using (h (e.symm x) (e.symm y)).symm) _).mpr p.property⟩
  left_inv p := by ext x; simp
  right_inv p := by ext x; simp
  map_mul' p q := Subtype.ext (map_mul e.permCongrHom p.val q.val)

abbrev LooplessRel.pointGroup (R : LooplessRel V) := relGroup R.adj
abbrev DGraph.pointGroup (D : DGraph V E) := relGroup D.Arc
abbrev UGraph.pointGroup (G : UGraph V E) := relGroup G.Adj

theorem LooplessRel.pointGroup_set (R : LooplessRel V) :
    (↑R.pointGroup : Set (Equiv.Perm V)) = R.automorphisms := rfl

theorem LooplessRel.complement_group (R : LooplessRel V) :
    R.pointGroup = R.complement.pointGroup :=
  SetLike.coe_injective R.complement_aut

theorem DGraph.reverse_group (D : DGraph V E) : D.pointGroup = D.reverse.pointGroup := by
  have r (x y) : D.reverse.Arc x y ↔ D.Arc y x := by
    simp [DGraph.reverse,DGraph.Arc,Prod.ext_iff,and_comm]
  ext p
  change (∀ x y, D.Arc x y ↔ _) ↔ ∀ x y, D.reverse.Arc x y ↔ _
  simp only [r]
  exact ⟨fun h x y => h y x,fun h x y => h y x⟩

def DGraph.Iso.group {D : DGraph V E} {K : DGraph W F} (i : D.Iso K) :
    D.pointGroup ≃* K.pointGroup := relGroupIso i.vertex i.arc

def UGraph.Iso.group (i : G.Iso H) :
    G.pointGroup ≃* H.pointGroup := relGroupIso i.vertex i.adj

theorem image_isomorphic_iff {A B : Type*} [Group A] [Group B] [Finite A] (p : A →* B) :
    Nonempty (A ≃* p.range) ↔ Function.Injective p := by
  constructor
  · rintro ⟨e⟩ x y h
    exact (Finite.injective_iff_surjective_of_equiv e.toEquiv).mpr
      p.rangeRestrict_surjective (show p.rangeRestrict x = p.rangeRestrict y from Subtype.ext h)
  intro h
  exact ⟨MulEquiv.ofBijective p.rangeRestrict ⟨fun _ _ e => h (congrArg Subtype.val e),
    p.rangeRestrict_surjective⟩⟩

end
end Xu
