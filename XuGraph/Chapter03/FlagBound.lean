import XuGraph.Chapter03.PermutationRank
import XuGraph.Chapter03.PlatoTypes

namespace Xu.FlagCount
open Equiv Module
noncomputable section
variable {A : Type*}

abbrev Pair (A : Type*) := (A → ℚ) × (A → ℚ)

def row (p u : Perm A) : Pair A →ₗ[ℚ] (diff p).range :=
  (diff p).rangeRestrict.comp (show Pair A →ₗ[ℚ] (A → ℚ) from {
    toFun := fun f => f.1 ∘ u + f.2
    map_add' := by intros; ext; simp;ring
    map_smul' := by intros; ext; simp [mul_add] })

def pin (x : A) : Pair A →ₗ[ℚ] ℚ × ℚ where
  toFun f := (f.1 x,f.2 x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def compare (p q r : Perm A) (a b : A) : Pair A →ₗ[ℚ]
    (diff p).range × (diff q).range × (diff r).range × (ℚ × ℚ) × (ℚ × ℚ) :=
  (row p 1).prod ((row q p).prod ((row r (p*q)).prod ((pin a).prod (pin b))))

def Determines (p q : Perm A) (a b : A) : Prop :=
  ∀ f : A → ℚ, (∀ x, f (p x) = f x) → (∀ x, f (q x) = f x) → f a = 0 → f b = 0 → f = 0

variable [Fintype A] {p q r : Perm A} {a b : A}

theorem comparison_injective (m : p*q*r = 1) (t : Determines p q a b) :
    Function.Injective (compare p q r a b) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨f,g⟩ h
  have x (i : A) : (f (p i)+g (p i)) - (f i+g i) = 0 :=
    congrFun (congrArg (fun v => v.1.val) h) i
  have y (i : A) : (f (p (q i))+g (q i)) - (f (p i)+g i) = 0 :=
    congrFun (congrArg (fun v => v.2.1.val) h) i
  have z (i : A) : (f ((p*q*r) i)+g (r i)) - (f (p (q i))+g i) = 0 :=
    congrFun (congrArg (fun v => v.2.2.1.val) h) i
  have h1 : f a = 0 ∧ g a = 0 := Prod.mk.inj (congrArg (fun v => v.2.2.2.1) h)
  have h2 : f b = 0 ∧ g b = 0 := Prod.mk.inj (congrArg (fun v => v.2.2.2.2) h)
  obtain ⟨l,k⟩ := harmonic p q r g (by
    intro i
    have e := z i
    rw [m,Perm.one_apply] at e
    linarith [x i,y i])
  have u (i) : f (p i) = f i := by linarith [x i,l i]
  have v (i) : f (q i) = f i := by linarith [y i,k i,u (q i),u i]
  exact Prod.ext (t f u v h1.1 h2.1) (t g l k h1.2 h2.2)

theorem index_sum (m : p*q*r = 1) (t : Determines p q a b) :
    finrank ℚ (diff p).ker + finrank ℚ (diff q).ker + finrank ℚ (diff r).ker ≤ Fintype.card A + 4 := by
  have i := LinearMap.finrank_le_finrank_of_injective (comparison_injective m t)
  have j := (diff p).finrank_range_add_finrank_ker
  have k := (diff q).finrank_range_add_finrank_ker
  have l := (diff r).finrank_range_add_finrank_ker
  simp only [Pair,finrank_prod,finrank_pi,finrank_self] at i j k l
  omega

theorem flag_bound {h k v e f : ℕ} (shape : Solid) (c : shape.signature = (h,k,v,e,f))
    (m : p*q*r = 1) (t : Determines p q a b) (s : p^h = 1) (u : q^k = 1) (w : r^2 = 1) :
    Fintype.card A ≤ 4 * e := by
  have n : 0 < h ∧ 0 < k := by cases shape <;> simp [Solid.signature] at c <;> omega
  have i := index_sum m t
  have x := rank_bound p n.1 s
  have y := rank_bound q n.2 u
  have z := rank_bound r (by decide) w
  cases shape <;> simp [Solid.signature] at c <;> obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := c <;> omega

end
end Xu.FlagCount
