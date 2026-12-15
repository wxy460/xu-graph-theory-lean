import XuGraph.Chapter07.GrayWiresFive
import XuGraph.Chapter07.GrayWiresNine

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}

namespace Wiring

def Excluded (w : Wiring I m n) (K : Type) [Group K] : Prop :=
  ∀ {V W : Type} [Finite V] [Finite W] {R : V → W → Prop}, Board R → ¬Realized R w K

variable [Finite V] [Finite W] [Finite K] [Finite I] [Nonempty I] {w : Wiring I m n}

theorem Excluded.single (e : w.Excluded K) (z : w.Sound C) (a : Fits R p q C)
    (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (v : Nat.card I * Nat.card K = Nat.card V * 3) : False :=
  e h (realize z a d h o v)

theorem Excluded.both (e : w.Excluded K) (z : w.Sound C) (a : Both R p q C)
    (d : Paired R p q) (h : Board R) (o : Odd (Nat.card K))
    (v : Nat.card I * Nat.card K = Nat.card V * 3) : False :=
  a.elim (fun u => e.single z u d h o v)
    (fun u => e.single z u d.turn h.turn o (h.equal ▸ v))

end Wiring

def RejectNine (K : Type) [Group K] :=
  wires0.Excluded K ∧
  wires1.Excluded K ∧
  wires2.Excluded K ∧
  wires3.Excluded K ∧
  wires4.Excluded K ∧
  wires5.Excluded K ∧
  wires6.Excluded K ∧
  wires7.Excluded K

def RejectFive (K : Type) [Group K] :=
  wires8.Excluded K ∧
  wires9.Excluded K ∧
  wires10.Excluded K ∧
  wires11.Excluded K ∧
  wires12.Excluded K ∧
  wires13.Excluded K

variable [Finite V] [Finite W] [Finite K]

theorem RejectNine.reject (e : RejectNine K)
    (d : Paired R p q) (h : Board R) (c : Nat.card K = 9)
    (a : NineForms R p q (Nat.card V)) : False := by
  have o : Odd (Nat.card K) := by rw [c];decide
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7⟩ := e
  rcases a with ⟨n,a⟩|⟨n,a⟩|⟨n,a|a|a⟩|⟨n,a|a|a⟩
  · exact b0.single wires0_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b1.single wires1_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b2.both wires2_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b3.both wires3_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b4.single wires4_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b5.single wires5_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b6.both wires6_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b7.single wires7_sound a d h o (by rw [Nat.card_fin,c,n])

theorem RejectFive.reject (e : RejectFive K)
    (d : Paired R p q) (h : Board R) (c : Nat.card K = 5)
    (n : Nat.card V = 20) (a : FiveForms R p q) : False := by
  have o : Odd (Nat.card K) := by rw [c];decide
  obtain ⟨b8,b9,b10,b11,b12,b13⟩ := e
  rcases a with a|a|a|a|a|a
  · exact b8.single wires8_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b9.single wires9_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b10.single wires10_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b11.single wires11_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b12.single wires12_sound a d h o (by rw [Nat.card_fin,c,n])
  · exact b13.single wires13_sound a d h o (by rw [Nat.card_fin,c,n])

omit [Finite K] in
theorem Board.by_wires (h : Board R)
    (n : ∀ (K : Type) [Group K] [Finite K], Nat.card K = 9 → RejectNine K)
    (f : ∀ (K : Type) [Group K] [Finite K], Nat.card K = 5 → RejectFive K) : 27 ≤ Nat.card V := by
  by_contra! k
  obtain ⟨U,a⟩ := h.frames k
  have d := (paired R).sub U
  rcases a with ⟨c,b⟩|⟨c,l,b⟩
  · exact (n U c).reject d h c b
  exact (f U c).reject d h c l b

end Flags.Cubic

end
end Xu
