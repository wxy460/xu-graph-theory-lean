import XuGraph.Chapter07.GrayCore

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

open MulAction

structure Active (R : V → W → Prop) (p : K →* Equiv.Perm V)
    (q : K →* Equiv.Perm W) : Prop extends Paired R p q where
  trans : ∀ x y z t, R x y → R z t → ∃ g, p g x = z ∧ q g y = t

theorem Active.turn (d : Active R p q) : Active (flip R) q p := by
  refine ⟨d.toPaired.turn,?_⟩
  intro a b c e i j
  obtain ⟨g,w,v⟩ := d.trans b a e c i j
  exact ⟨g,v,w⟩

theorem Board.active (h : Board R) : Active R (L R) (T R) := by
  refine ⟨paired R,?_⟩
  intro x a y b i j
  obtain ⟨g,f,l,u,v⟩ := h.move x a y b i j
  exact ⟨⟨(g,f),l⟩,u,v⟩

def atVertex (p : K →* Equiv.Perm V) (x : V) : Subgroup K :=
  (stabilizer (Equiv.Perm V) x).comap p

abbrev Paired.onNeighbors (d : Paired R p q) (x : V) : MulAction (atVertex p x) {y // R x y} := {
    smul g y := ⟨q g.val y.val,by
      have i : p g.val x = x := g.property
      simpa only [i] using (d.act g.val _ _).mp y.property⟩
    one_smul y := Subtype.ext (show q 1 y.val = _ by simp)
    mul_smul g k y := Subtype.ext (show q (g.val*k.val) y.val = _ by rw [map_mul];rfl)
  }

theorem Paired.common_neighbor (d : Paired R p q) (h : Board R) (s : IsPGroup 2 K)
    (x : V) : ∃ y, R x y ∧ ∀ g, p g x = x → q g y = y := by
  let A := atVertex p x
  letI := d.onNeighbors x
  obtain ⟨y,w⟩ := (s.to_subgroup A).nonempty_fixed_point_of_prime_not_dvd_card {y // R x y}
    (by rw [h.left];decide)
  exact ⟨y.val,y.property,fun g a =>
    congrArg Subtype.val (mem_fixedPoints.mp w (⟨g,a⟩ : A))⟩

variable {U : Subgroup K}

theorem Active.local_fixed (d : Active R p q) (h : Board R) (s : IsPGroup 2 U)
    (r : U.Normal) (j : R x a) {g : K} (i : g ∈ U) (f : p g x = x) :
    q g a = a := by
  obtain ⟨b,k,m⟩ := (d.toPaired.sub U).common_neighbor h s x
  obtain ⟨v,t,l⟩ := d.trans x b x a k j
  have w : q (v⁻¹*g*v) b = b := m ⟨_,r.conj_mem' g i v⟩ (by
    change p (v⁻¹*g*v) x = x
    have z : (p v).symm x = x := (p v).symm_apply_eq.mpr t.symm
    simp [t,f,z])
  have y : (q v).symm (q g (q v b)) = b := by simpa using w
  rw [(q v).symm_apply_eq] at y
  rwa [l] at y

theorem Active.normal_free (d : Active R p q) (h : Board R) (s : IsPGroup 2 U)
    (r : U.Normal) : FreeOn (p.comp U.subtype) := by
  refine free_iff.mpr fun x g t => ?_
  change p g.val x = x at t
  have w := h.linked (fun v => p g.val v = v) (fun y => q g.val y = y)
    (fun u y j => ⟨fun e => d.local_fixed h s r j g.property e,
      fun e => d.turn.local_fixed h.turn s r (x := y) (a := u) j g.property e⟩)
  have k (a : W) := (w x a).mp t
  obtain ⟨y,_⟩ := h.exists_right x
  exact Subtype.ext (d.faith _ (Equiv.ext fun z => (w z y).mpr (k y)) (Equiv.ext k))

end Flags.Cubic

end
end Xu
