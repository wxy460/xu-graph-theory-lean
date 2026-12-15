import XuGraph.Chapter07.GrayPowerTwo

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {I J : Type} {D : Bool → I → Bool → I} {L₀ : I → Flag R}

def Joint (s : Bool) (a b : Flag R) :=
  if s then a.val.2 = b.val.2 else a.val.1 = b.val.1

theorem Joint.symm {s : Bool} {i j : Flag R} (a : Joint s i j) : Joint s j i := by
  cases s <;> exact Eq.symm a

theorem Joint.trans {s : Bool} {i j k : Flag R} (a : Joint s i j) (b : Joint s j k) :
    Joint s i k := by
  cases s <;> exact Eq.trans a b

theorem Board.joint_count (h : Board R) (s : Bool) (i : Flag R) :
    Nat.card {j // Joint s i j} = 3 := by
  rcases i with ⟨⟨x,y⟩,a⟩
  cases s
  · let e : {j // Joint false (⟨(x,y),a⟩ : Flag R) j} ≃ {v // R x v} :=
      ⟨fun j => ⟨j.val.val.2,by
        have t : x = j.val.val.1 := j.property
        exact (congrArg (fun z => R z j.val.val.2) t).mpr j.val.property⟩,fun t => ⟨⟨(x,t.val),t.property⟩,rfl⟩,
        fun j => Subtype.ext (Subtype.ext (Prod.ext j.property rfl)),fun _ => rfl⟩
    exact (Nat.card_congr e).trans (h.left x)
  let e : {j // Joint true (⟨(x,y),a⟩ : Flag R) j} ≃ {v // R v y} :=
    ⟨fun j => ⟨j.val.val.1,by
      have t : y = j.val.val.2 := j.property
      exact (congrArg (R j.val.val.1) t).mpr j.val.property⟩,fun t => ⟨⟨(t.val,y),t.property⟩,rfl⟩,
        fun j => Subtype.ext (Subtype.ext (Prod.ext rfl j.property)),fun _ => rfl⟩
  exact (Nat.card_congr e).trans (h.right y)

theorem Board.flag_const (h : Board R) (P : Flag R → Prop)
    (z : ∀ s i j, Joint s i j → P i → P j) (i j : Flag R) (b : P i) : P j := by
  let f (x : V) := ∃ e : Flag R, e.val.1 = x ∧ P e
  let g (a : W) := ∃ e : Flag R, e.val.2 = a ∧ P e
  have l (x a) (u : R x a) : f x ↔ g a := by
    constructor
    · rintro ⟨t,rfl,w⟩
      exact ⟨⟨(t.val.1,a),u⟩,rfl,z false t _ rfl w⟩
    rintro ⟨t,rfl,w⟩
    exact ⟨⟨(x,t.val.2),u⟩,rfl,z true t _ rfl w⟩
  obtain ⟨t,k,m⟩ := (h.linked f g l i.val.1 j.val.2).mp ⟨i,rfl,b⟩
  exact z true t j k m

structure Follows (L : I → Flag R) (D : Bool → I → Bool → I) : Prop where
  meet : ∀ s i t, Joint s (L i) (L (D s i t))
  move : ∀ s i t, L (D s i t) ≠ L i
  apart : ∀ s i, L (D s i false) ≠ L (D s i true)

variable [Finite V] [Finite W]

theorem Follows.exhaust (z : Follows L₀ D) (h : Board R) (s : Bool) (i : I) (j : Flag R)
    (m : Joint s (L₀ i) j) (k : j ≠ L₀ i) : ∃ t, j = L₀ (D s i t) := by
  have u : Joint s (L₀ i) (L₀ i) := by cases s <;> rfl
  rcases within_three (h.joint_count s (L₀ i)) u (z.meet s i false) (z.meet s i true)
    (z.move s i false).symm (z.move s i true).symm (z.apart s i) m with t|t|t
  · exact (k t).elim
  · exact ⟨false,t⟩
  exact ⟨true,t⟩

theorem Follows.onto [Nonempty I] (z : Follows L₀ D) (h : Board R) :
    Function.Surjective L₀ := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro j
  refine h.flag_const (fun e => ∃ k, L₀ k = e) ?_ (L₀ i) j ⟨i,rfl⟩
  rintro s _ v a ⟨t,rfl⟩
  by_cases k : v = L₀ t
  · exact ⟨t,k.symm⟩
  obtain ⟨u,w⟩ := z.exhaust h s t v a k
  exact ⟨_,w.symm⟩

def Plays (R : V → W → Prop) (D : Bool → I → Bool → I) : Prop :=
  ∃ L : I ≃ Flag R, Follows L D

theorem Follows.plays [Finite I] [Nonempty I] (z : Follows L₀ D) (h : Board R)
    (s : Nat.card I = Nat.card V * 3) : Plays R D :=
  ⟨Equiv.ofBijective L₀ ((Nat.bijective_iff_surjective_and_card _).mpr
    ⟨z.onto h,s.trans h.count.symm⟩),z⟩

end Flags.Cubic

end
end Xu
