import XuGraph.Chapter07.GrayStabilizers

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Relation
variable {S : W → W → Prop} {π : V → W} {p : ℕ}


theorem three_fixed [Finite V] {g : Equiv.Perm V} (o : orderOf g = p)
    (prime : p.Prime) (big : 3 < p) {r : V → Prop} (a : Nat.card {z // r z} = 3)
    (act : ∀ y, r y → r (g y)) (t : r y) : g y = y := by
  have small {k : ℕ} (i : 0 < k) (j : k ≤ 3) (d : (g ^ k) y = y) : g y = y := by
    have co : k.Coprime (orderOf g) := by
      rw [o,Nat.coprime_comm,prime.coprime_iff_not_dvd]
      exact Nat.not_dvd_of_pos_of_lt i (j.trans_lt big)
    obtain ⟨k,e⟩ := exists_pow_eq_self_of_coprime co
    exact (congrArg (fun f : Equiv.Perm V => f y) e).symm.trans
      (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self d k)
  by_contra h
  have b : g (g y) ≠ y := fun i => h (small (k := 2) (by decide) (by decide)
    (by rw [pow_two];exact i))
  have c : g (g y) ≠ g y := g.injective.ne h
  rcases within_three a t (act _ t) (act _ (act _ t)) (Ne.symm h) (Ne.symm b)
    (Ne.symm c) (act _ (act _ (act _ t))) with f|f|f
  · exact h (small (k := 3) (by decide) (by decide) (by rw [pow_succ,pow_two];exact f))
  · exact b (g.injective f)
  exact c (g.injective f)

theorem stabilizer_prime [Finite V] [hp : Fact p.Prime] (big : 3 < p)
    (a : ∀ x, Nat.card {z // F x z} = 3) (r : ∀ x y, ReflTransGen F x y) (x : V) :
    ¬p ∣ Nat.card (atVertex (relGroup F).subtype x) := by
  intro d
  let A := atVertex (relGroup F).subtype x
  obtain ⟨g,og⟩ := exists_prime_orderOf_dvd_card' p d
  have e : orderOf g.val.val = p := by
    exact (orderOf_injective _ (relGroup F).subtype_injective g.val).trans
      ((orderOf_injective _ A.subtype_injective g).trans og)
  have fixed (y : V) : g.val.val y = y := by
    induction r x y with
    | refl => exact g.property
    | @tail u v _ t ih =>
      exact three_fixed e hp.out big (a u)
        (fun z l => by simpa [ih] using (g.val.property _ _).mp l) t
  exact hp.out.ne_one (e.symm.trans (orderOf_eq_one_iff.mpr (Equiv.ext fixed)))

theorem transitive_size [Finite V] (t : PointTransitive F) (x : V) :
    Nat.card V * Nat.card (atVertex (relGroup F).subtype x) = Nat.card (relGroup F) := by
  have b : Nat.card (Row (relGroup F).subtype x) = Nat.card V :=
    Nat.card_congr (Equiv.subtypeUnivEquiv fun y => t x y)
  rw [← b]
  exact row_stabilizer _ _

end Flags.Cubic

end
end Xu
