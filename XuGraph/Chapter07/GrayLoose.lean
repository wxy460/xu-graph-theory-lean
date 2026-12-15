import XuGraph.Chapter07.GrayPowerTwo

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}

def Loose (p : K →* Equiv.Perm V) (x : V) := Function.Injective (fun g => p g x)

theorem loose_iff : Loose p x ↔ ∀ g, p g x = x → g = 1 := by
  constructor
  · exact fun i g h => i (a₁ := g) (a₂ := 1) (by simp [h])
  intro i g k e
  change p g x = p k x at e
  exact inv_mul_eq_one.mp (i _ (by simp [map_mul,← e]))

theorem loose_move (p : K →* Equiv.Perm V) (g : K) (x : V) :
    Loose p (p g x) ↔ Loose p x := by
  have t (g : K) (y : V) (j : Loose p y) : Loose p (p g y) := by
    intro a b e
    exact mul_right_cancel (j (a₁ := a*g) (a₂ := b*g) (by simpa only [map_mul] using e))
  exact ⟨fun s => by simpa using t g⁻¹ _ s,t g x⟩

def loosePerm (p : K →* Equiv.Perm V) : K →* Equiv.Perm (Subtype (Loose p)) where
  toFun g := (p g).subtypePerm (loose_move p g)
  map_one' := by ext; simp
  map_mul' := by intros;ext; simp

theorem loose_free (p : K →* Equiv.Perm V) : FreeOn (loosePerm p) :=
  fun u _ _ e => u.property (congrArg Subtype.val e)

variable [Finite V] [Finite W]

theorem Paired.leaf_neighbors (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (l : ¬Loose p x) (j : R x a) (k : R x b) :
    ∃ g, p g x = x ∧ q g a = b := by
  obtain ⟨g,_,s⟩ := d.spin_orbit h o l j
  obtain ⟨t,r⟩ := (s.row b).mp k
  exact ⟨g^t.val,by rw [map_pow];exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self s.fixed _,r⟩

theorem Paired.leaf_parent [Finite K] (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (s : Nat.card K < Nat.card V) (r : R x a) (l : ¬Loose q a) : Loose p x := by
  by_contra u
  let f (t : V) := ∃ g, p g x = t
  let z (t : W) := ∃ g, q g a = t
  have w (t v) (i : R t v) : f t ↔ z v := by
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨k,_,m⟩ := d.leaf_neighbors h o (by rwa [loose_move]) ((d.act g _ _).mp r) i
      exact ⟨k*g,by simp [m]⟩
    rintro ⟨g,rfl⟩
    obtain ⟨k,_,m⟩ := d.turn.leaf_neighbors h.turn o (x := q g a) (a := p g x)
      (b := t) (by rwa [loose_move]) ((d.act g _ _).mp r) i
    exact ⟨k*g,by simp [m]⟩
  exact s.not_ge (Nat.card_le_card_of_surjective (fun g => p g x)
    (fun y => (h.linked f z w y a).mpr ⟨1,by simp⟩))

end Flags.Cubic

end
end Xu
