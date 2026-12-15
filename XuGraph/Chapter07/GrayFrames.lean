import XuGraph.Chapter07.GrayFiveForms

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {I J : Type} {v₀ : I → V} {w₀ : J → W}

theorem Trunks.flags {i : I} {j : J} (u : Trunks p v₀) (v : Trunks q w₀)
    (d : Paired R p q) (g k : K) :
    R (p g (v₀ i)) (q k (w₀ j)) ↔ ∃! e : K × {z // R (v₀ i) (q z (w₀ j))},
      p e.1 (v₀ i) = p g (v₀ i) ∧ q (e.1*e.2.val) (w₀ j) = q k (w₀ j) := by
  constructor
  · intro r
    refine ⟨(g,⟨_,(d.shift _ _ _ _).mp r⟩),⟨rfl,by simp⟩,?_⟩
    rintro ⟨a,⟨t,m⟩⟩ ⟨f,e⟩
    have w : a = g := (u.unique f).2
    subst a
    exact Prod.ext rfl (Subtype.ext (eq_inv_mul_iff_mul_eq.mpr (v.unique e).2))
  rintro ⟨⟨a,e⟩,⟨f,z⟩,_⟩
  have w : a = g := (u.unique f).2
  subst a
  rw [← z]
  simpa using (d.act g _ _).mp e.property

def Frame (R : V → W → Prop) (U : Subgroup (motion R)) (n : ℕ) : Prop :=
  let p := (L R).comp U.subtype
  let q := (T R).comp U.subtype
  (Nat.card U = 9 ∧ NineForms R p q n) ∨
  (Nat.card U = 5 ∧ n = 20 ∧ FiveForms R p q)

theorem Board.frames [Finite V] [Finite W] (h : Board R) (b : Nat.card V < 27) :
    ∃ U : Subgroup (motion R), Frame R U (Nat.card V) := by
  have i := h.five b
  simp only [Finset.mem_insert,Finset.mem_singleton] at i
  by_cases j : Nat.card V = 20
  · obtain ⟨U,e⟩ := h.pick (n := 1) (by decide : Nat.Prime 5) (by rw [j];decide)
    exact ⟨U,.inr ⟨e,j,((paired R).sub U).five_forms h e j⟩⟩
  obtain ⟨U,e⟩ := h.pick (n := 2) Nat.prime_three (by omega)
  exact ⟨U,.inl ⟨e,((paired R).sub U).nine_forms h e (by omega)⟩⟩

end Flags.Cubic

end
end Xu
