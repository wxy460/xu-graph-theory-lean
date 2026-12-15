import XuGraph.Chapter07.GrayTwoRows

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

theorem free_three [Finite W] {P : W → Prop} {f : Equiv.Perm W} (s : Nat.card (Subtype P) = 3)
    (i : ∀ y, P y → P (f y)) (e : ∀ y, P y → f y ≠ y)
    (o : Odd n) (u : f ^ n = 1) (j : P a) (k : P b) :
    b = a ∨ b = f a ∨ b = f (f a) :=
  within_three s j (i _ j) (i _ (i _ j)) (e a j).symm
    (fun z => e a j (fixed_odd u o z.symm)) (f.injective.ne (e a j).symm) k

structure Spin (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W)
    (x : V) (a : W) (g : K) : Prop where
  fixed : p g x = x
  cube : g ^ 3 = 1
  row : ∀ b, R x b ↔ ∃ t : Fin 3, q (g ^ t.val) a = b

theorem Paired.spin_orbit [Finite V] [Finite W] (d : Paired R p q) (h : Board R)
    (o : Odd (Nat.card K)) (s : ¬Function.Injective (fun g => p g x)) (j : R x a) :
    ∃ g, g ≠ 1 ∧ Spin R p q x a g := by
  unfold Function.Injective at s
  push Not at s
  obtain ⟨g,t,m,n⟩ := s
  let v := g⁻¹*t
  have e : v ≠ 1 := fun u => n (inv_mul_eq_one.mp u)
  have i : p v x = x := by simp [v,← m]
  have w (y : W) (u : R x y) : R x (q v y) := by simpa [i] using (d.act v x y).mp u
  have r (y : W) (u : R x y) : q v y ≠ y :=
    fun z => e (d.fixed h (every_pow _) o u i z)
  refine ⟨v,e,i,d.cube h o i,fun b => ⟨fun k => ?_,?_⟩⟩
  · rcases free_three (h.left x) w r o (by rw [← map_pow,every_pow,map_one]) j k with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
    · exact ⟨2,by change q (v^2) a = _;rw [pow_two,map_mul];rfl⟩
  rintro ⟨u,rfl⟩
  have z : p (v^u.val) x = x := by
    rw [map_pow]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self i _
  simpa only [z] using (d.act (v^u.val) x a).mp j

theorem Paired.spin [Finite V] [Finite W] (d : Paired R p q) (h : Board R)
    (o : Odd (Nat.card K)) (l : Nat.card V < Nat.card K) (j : R x a) :
    ∃ g, Spin R p q x a g := by
  have s : ¬Function.Injective (fun g => p g x) :=
    fun w => l.not_ge (Nat.card_le_card_of_injective _ w)
  obtain ⟨g,_,r⟩ := d.spin_orbit h o s j
  exact ⟨g,r⟩

variable [Finite V] [Finite W]

theorem Paired.moves_all (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : Nat.card V < Nat.card K) (j : R x a) (k : R x b) :
    ∃ g, p g x = x ∧ q g a = b := by
  obtain ⟨g,u⟩ := d.spin h o l j
  obtain ⟨t,r⟩ := (u.row b).mp k
  exact ⟨g^t.val,by rw [map_pow];exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self u.fixed _,r⟩

theorem Paired.over (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : Nat.card V < Nat.card K) (j : R x a) (k : R y b) :
    ∃ g, p g x = y ∧ q g a = b := by
  let f (t : V) := ∃ g, p g x = t
  let z (s : W) := ∃ g, q g a = s
  have w (t s) (r : R t s) : f t ↔ z s := by
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨u,_,v⟩ := d.moves_all h o l ((d.act g _ _).mp j) r
      exact ⟨u*g,by simp [v]⟩
    rintro ⟨g,rfl⟩
    obtain ⟨u,_,v⟩ := d.turn.moves_all h.turn o (h.equal ▸ l)
      (x := q g a) (a := p g x) (b := t) ((d.act g _ _).mp j) r
    exact ⟨u*g,by simp [v]⟩
  obtain ⟨g,rfl⟩ := (h.linked f z w y a).mpr ⟨1,by simp⟩
  obtain ⟨u,i,t⟩ := d.moves_all h o l ((d.act g _ _).mp j) k
  exact ⟨u*g,by simp [i,t]⟩

theorem Paired.whole [Finite K] (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : Nat.card V < Nat.card K) : Nat.card K = Nat.card V * 3 := by
  obtain ⟨x,a,j⟩ := h.occurs
  let r (g : K) : Flag R := ⟨(p g x,q g a),(d.act g x a).mp j⟩
  have m : Function.Bijective r := by
    constructor
    · intro g k e
      exact d.flag_inj h o j (congrArg Subtype.val e)
    rintro ⟨⟨y,b⟩,k⟩
    obtain ⟨g,i,t⟩ := d.over h o l j (y := y) (b := b) k
    exact ⟨g,Subtype.ext (Prod.ext i t)⟩
  exact (Nat.card_congr (Equiv.ofBijective _ m)).trans h.count

theorem Board.not_twice_power (h : Board R) (s : Nat.card V = 2 * 3 ^ n) : False := by
  obtain ⟨U,c⟩ := h.pick (n := n+1) Nat.prime_three
    (by rw [s,pow_succ,mul_assoc];exact dvd_mul_left _ _)
  rw [pow_succ] at c
  have a : Odd (Nat.card U) := by rw [c];exact (by decide : Odd 3).pow.mul (by decide)
  have z : 0 < 3 ^ n := by positivity
  have w := ((paired R).sub U).whole h a (by omega)
  omega

end Flags.Cubic

end
end Xu
