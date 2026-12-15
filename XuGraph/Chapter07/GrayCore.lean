import XuGraph.Chapter07.GrayReduction
import Mathlib.GroupTheory.IndexNormal

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

open MulAction Subgroup

variable [Finite V] [Finite W]

theorem Board.flag_two (h : Board R) (f : Flag R) :
    ∃ k, Nat.card (stabilizer (motion R) f) = 2^k := by
  let S := stabilizer (motion R) f
  rcases (Nat.card S).eq_two_pow_or_exists_odd_prime_and_dvd with r|⟨l,m,i,j⟩
  · exact r
  haveI : Fact l.Prime := ⟨m⟩
  obtain ⟨g,b⟩ := exists_prime_orderOf_dvd_card' _ i
  have t : g.val • f = f := mem_stabilizer_iff.mp g.property
  have s : g.val^l = 1 := by
    rw [← b]
    exact congrArg S.subtype (pow_orderOf_eq_one g)
  have r : g = 1 := Subtype.ext (h.stationary s j f.property
    (congrArg (fun z : Flag R => z.val.1) t) (congrArg (fun z : Flag R => z.val.2) t))
  exact (m.ne_one (b.symm.trans (orderOf_eq_one_iff.mpr r))).elim

theorem Board.motion_order (h : Board R) : ∃ k, Nat.card (motion R) = Nat.card V * 3 * 2^k := by
  obtain ⟨x,y,a⟩ := h.occurs
  let f : Flag R := ⟨(x,y),a⟩
  letI := h.flags
  letI := Fintype.ofFinite (motion R)
  letI := Fintype.ofFinite (Flag R)
  obtain ⟨k,r⟩ := h.flag_two f
  have c := card_orbit_mul_card_stabilizer_eq_card_group (motion R) f
  simp only [← Nat.card_eq_fintype_card,orbit_eq_univ,Nat.card_univ,h.count,r] at c
  exact ⟨k,c.symm⟩

theorem Board.core (h : Board R) (s : Nat.card V = 2^n) :
    ∃ U : Subgroup (motion R), U.Normal ∧ IsPGroup 2 U ∧ Nat.card V ≤ 2 * Nat.card U := by
  obtain ⟨k,t⟩ := h.motion_order
  have b : Nat.card (motion R) = 2^(n+k)*3 := by rw [t,s,pow_add];ac_rfl
  obtain ⟨U,i⟩ := Sylow.exists_subgroup_card_pow_prime 2 (n := n+k)
    (by rw [b];exact dvd_mul_right _ _)
  have u : U.index = 3 := by
    have l := U.card_mul_index
    rw [i,b] at l
    exact Nat.eq_of_mul_eq_mul_left (by positivity) l
  have m : U.normalCore.index ∣ 6 := by
    rw [normalCore_eq_ker,index_ker]
    have r := card_subgroup_dvd_card (toPermHom (motion R) (motion R ⧸ U)).range
    rw [Nat.card_perm,← U.index_eq_card,u] at r
    exact r
  refine ⟨U.normalCore,U.normalCore_normal,?_,?_⟩
  · exact (IsPGroup.of_card i).of_injective (inclusion U.normalCore_le)
      (inclusion_injective U.normalCore_le)
  have r := Nat.le_of_dvd (by decide : 0 < 6) m
  have e : Nat.card (motion R) ≤ Nat.card U.normalCore * 6 :=
    U.normalCore.card_mul_index ▸ Nat.mul_le_mul_left _ r
  have f : Nat.card V * 3 ≤ Nat.card (motion R) := by
    rw [t]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  omega

end Flags.Cubic

end
end Xu
