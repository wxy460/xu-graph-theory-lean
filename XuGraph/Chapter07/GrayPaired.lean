import XuGraph.Chapter07.GraySpread

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

structure Paired (R : V → W → Prop) (p : K →* Equiv.Perm V)
    (q : K →* Equiv.Perm W) : Prop where
  act : ∀ g, Iso R (p g) (q g)
  faith : ∀ g, p g = 1 → q g = 1 → g = 1

theorem Paired.turn (d : Paired R p q) : Paired (flip R) q p :=
  ⟨fun g x y => d.act g y x,fun g i j => d.faith g j i⟩

theorem Paired.sub (d : Paired R p q) (U : Subgroup K) :
    Paired R (p.comp U.subtype) (q.comp U.subtype) :=
  ⟨fun g => d.act g.val,fun g i j => Subtype.ext (d.faith g.val i j)⟩

theorem paired (R : V → W → Prop) : Paired R (L R) (T R) := by
  refine ⟨keep,fun g i j => motion_ext ?_ ?_⟩
  · intro x
    rw [i,map_one]
  intro y
  rw [j,map_one]

theorem Paired.shift (d : Paired R p q) (g k : K) (x : V) (a : W) :
    R (p g x) (q k a) ↔ R x (q (g⁻¹ * k) a) := by
  simpa [map_mul,map_inv] using d.act g⁻¹ (p g x) (q k a)

theorem Paired.lift (d : Paired R p q) {A : Type} [Group A] (e : A →* K)
    (i : Function.Injective e) : Paired R (p.comp e) (q.comp e) :=
  ⟨fun g => d.act _,fun g a b => i (by rw [map_one];exact d.faith _ a b)⟩

theorem every_pow (g : K) : g ^ Nat.card K = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard g)

def FreeOn (p : K →* Equiv.Perm V) := ∀ x, Function.Injective (fun g => p g x)

theorem free_iff : FreeOn p ↔ ∀ (x : V) (g : K), p g x = x → g = 1 := by
  constructor
  · intro f x g h
    apply f x
    simp [h]
  intro i x g k h
  change p g x = p k x at h
  apply inv_mul_eq_one.mp
  exact i x _ (by simp [map_mul,← h])

variable [Finite V] [Finite W]

theorem Paired.fixed (d : Paired R p q) (h : Board R) {g : K} (e : g ^ n = 1) (o : Odd n)
    (r : R x a) (c : p g x = x) (b : q g a = a) : g = 1 := by
  obtain ⟨u,v⟩ := h.spread (d.act g) (by rw [← map_pow,e,map_one])
    (by rw [← map_pow,e,map_one]) o r c b
  exact d.faith _ u v

theorem Paired.flag_inj (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (r : R x a) : Function.Injective (fun g => (p g x,q g a)) := by
  intro g k t
  obtain ⟨i,j⟩ := Prod.mk.inj t
  exact inv_mul_eq_one.mp (d.fixed h (every_pow _) o r
    (by simp [map_mul,← i]) (by simp [map_mul,← j]))

theorem Paired.cube (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    {g : K} (c : p g x = x) : g^3 = 1 := by
  obtain ⟨a,i⟩ := h.exists_right x
  by_cases k : q g a = a
  · rw [d.fixed h (every_pow _) o i c k,one_pow]
  have u (z : W) (s : R x z) : R x (q g z) := by simpa [c] using (d.act g x z).mp s
  have l : q g (q g a) ≠ a := fun b =>
    k (fixed_odd (by rw [← map_pow,every_pow,map_one]) o b)
  have m := (q g).injective.ne k
  rcases within_three (h.left x) i (u a i) (u _ (u a i)) (Ne.symm k)
    (Ne.symm l) (Ne.symm m) (u _ (u _ (u a i))) with t|t|t
  · refine d.fixed h (every_pow _) o i ?_ ?_
    · rw [map_pow];exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self c _
    · rw [map_pow,pow_succ,pow_two];exact t
  · exact (l ((q g).injective t)).elim
  exact (m ((q g).injective t)).elim

theorem Paired.free (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (w : Nat.Coprime (Nat.card K) 3) : FreeOn p := by
  refine free_iff.mpr fun x g a => orderOf_eq_one_iff.mp ?_
  exact Nat.eq_one_of_dvd_coprimes w (orderOf_dvd_natCard _)
    (orderOf_dvd_iff_pow_eq_one.mpr (d.cube h o a))

end Flags.Cubic

end
end Xu
