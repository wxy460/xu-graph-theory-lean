import XuGraph.Chapter07.FruchtLevels

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [Group Γ] {s : ℕ} {f : Fin s → Γ} {x y z : Γ} {i k : Fin s} {b c : Bool} {j d : ℕ}

open Point Edge

def palette (f : Fin s → Γ) := univ.image f

theorem keeps (q : colorGroup (palette f)) (x : Γ) (i : Fin s) :
    q.val (x * f i) = q.val x * f i :=
  q.property _ _ (mem_image_of_mem f (mem_univ i))

def repaint (p : Equiv.Perm Γ) : Point Γ s → Point Γ s
  | site x => site (p x)
  | arm x i b j h => arm (p x) i b j h

def permute (s : ℕ) (p : Equiv.Perm Γ) : Equiv.Perm (Point Γ s) where
  toFun := repaint p
  invFun := repaint p.symm
  left_inv := by intro v;cases v <;> simp [repaint]
  right_inv := by intro v;cases v <;> simp [repaint]

theorem map_tip (p : colorGroup (palette f)) (x : Γ) (i : Fin s) (b : Bool) :
    p.val (tip f x i b) = tip f (p.val x) i b := by
  cases b
  · rfl
  exact keeps p _ _

theorem preserves (p : colorGroup (palette f)) : permute s p.val ∈ Aut f := by
  intro u v
  change _ ↔ (graph f).Adj (repaint p.val u) (repaint p.val v)
  cases u <;> cases v <;> simp only [repaint,site_arm,arm_site,arm_arm,site_site,
    ← map_tip p,Equiv.apply_eq_iff_eq]

def extend (f : Fin s → Γ) : colorGroup (palette f) →* Aut f where
  toFun p := ⟨permute s p.val,preserves p⟩
  map_one' := by apply Subtype.ext;ext u;cases u <;> rfl
  map_mul' p q := by apply Subtype.ext;ext u;cases u <;> rfl

theorem extend_injective (f : Fin s → Γ) : Function.Injective (extend f) := by
  intro p q h
  apply Subtype.ext
  ext x
  have m : site (s := s) (p.val x) = site (q.val x) :=
    DFunLike.congr_fun (congrArg Subtype.val h) (site x)
  exact Point.site.inj m

variable (n : 2 ≤ s)
include n

def onSites (n : 2 ≤ s) (p : Aut f) (x : Γ) : Γ := (site_image n p x).choose

theorem onSites_apply (p : Aut f) (x : Γ) :
    p.val (site x) = site (onSites n p x) := (site_image n p x).choose_spec

theorem onSites_left (p : Aut f) : Function.LeftInverse (onSites n p⁻¹) (onSites n p) := by
  intro x
  apply Point.site.inj (s := s)
  rw [← onSites_apply,← onSites_apply]
  exact p.val.symm_apply_apply _

def restrict (n : 2 ≤ s) (p : Aut f) : Equiv.Perm Γ where
  toFun := onSites n p
  invFun := onSites n p⁻¹
  left_inv := onSites_left n p
  right_inv := by simpa using onSites_left n p⁻¹

theorem marked_pair (p : Aut f) (x : Γ) (i : Fin s) :
    (∀ b, p.val (center x i b) = center (onSites n p x) i b) ∧
    onSites n p (x * f i) = onSites n p x * f i := by
  obtain ⟨y,u⟩ := marked_image n p x i false
  obtain ⟨z,v⟩ := marked_image n p x i true
  have a := (p.property _ _).mp
    (show (graph f).Adj (site x) (center x i false) from ⟨spoke x i false,rfl⟩)
  have r := (p.property _ _).mp
    (show (graph f).Adj (site (x * f i)) (center x i true) from ⟨spoke x i true,rfl⟩)
  have d := (p.property _ _).mp
    (show (graph f).Adj (center x i false) (center x i true) from ⟨bridge x i,rfl⟩)
  rw [u,v,arm_arm] at d
  rw [onSites_apply n,u,site_arm] at a
  rw [onSites_apply n,v,site_arm] at r
  have eq : onSites n p x = y := a.2
  have yz := d.1
  subst z
  subst y
  exact ⟨fun b => by cases b;exact u;exact v,r.2⟩

theorem restriction_color (p : Aut f) : restrict n p ∈ colorGroup (palette f) := by
  intro x g h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact (marked_pair n p x i).2

theorem extend_surjective (f : Fin s → Γ) : Function.Surjective (extend f) := by
  intro p
  refine ⟨⟨restrict n p,restriction_color n p⟩,Subtype.ext ?_⟩
  ext u
  cases u with
  | site x => exact (onSites_apply n p x).symm
  | arm x i b j h =>
    exact (arm_image n p ((marked_pair n p x i).1 b) h).choose_spec.symm

def groupIso (n : 2 ≤ s) (f : Fin s → Γ) : colorGroup (palette f) ≃* Aut f :=
  MulEquiv.ofBijective (extend f) ⟨extend_injective f,extend_surjective n f⟩

def fruchtIso [Finite Γ] (n : 2 ≤ s) (g : Generates (palette f)) :
    (graph f).pointGroup ≃* Γ :=
  ((colorIso g).trans (groupIso n f)).symm

end Frucht

end Cayley

end
end Xu
