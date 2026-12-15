import XuGraph.Chapter07.GrayOrbitLink

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}

structure Matches (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W)
    (x : Fin m → V) (y : Fin n → W) (A : Fin m → Fin n → ℕ) : Prop where
  left : Trunks p x
  right : Trunks q y
  cell : ∀ i j, weight R q (x i) (y j) = A i j

def Fits (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W)
    (A : Fin m → Fin n → ℕ) := ∃ x y, Matches R p q x y A

def Both (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W)
    (A : Fin m → Fin n → ℕ) := Fits R p q A ∨ Fits (flip R) q p A

theorem Matches.fits (a : Matches R p q x₀ y₀ C) : Fits R p q C := ⟨_,_,a⟩

theorem Matches.turn (a : Matches R p q x₀ y₀ C) (d : Paired R p q) :
    Matches (flip R) q p y₀ x₀ (flip C) :=
  ⟨a.right,a.left,fun i j => (d.symm_weight _ _).symm.trans (a.cell j i)⟩

theorem Matches.permute (a : Matches R p q x₀ y₀ C) (e : Equiv.Perm (Fin m))
    (f : Equiv.Perm (Fin n)) :
    Matches R p q (x₀ ∘ e) (y₀ ∘ f) (fun i j => C (e i) (f j)) :=
  ⟨a.left.renumber e,a.right.renumber f,fun i j => a.cell (e i) (f j)⟩

theorem Trunks.matches (l : Trunks p x₀) (r : Trunks q y₀) :
    Matches R p q x₀ y₀ (fun i j => weight R q (x₀ i) (y₀ j)) :=
  ⟨l,r,fun _ _ => rfl⟩

structure Shape (A : Fin m → Fin n → ℕ) : Prop where
  row : ∀ i, (∑ j, A i j) ≤ 3
  col : ∀ j, (∑ i, A i j) ≤ 3
  pos : ∀ i, ∃ j, 0 < A i j
  sup : ∀ j, ∃ i, 0 < A i j
  link : ∀ (f : Fin m → Prop) (g : Fin n → Prop), (∀ i j, 0 < A i j → (f i ↔ g j)) →
    ∀ i j, f i ↔ g j

theorem Shape.reverse (s : Shape C) : Shape (flip C) :=
  ⟨s.col,s.row,s.sup,s.pos,fun f g w i j => (s.link g f (fun u v k => (w v u k).symm) j i).symm⟩

theorem Shape.total (s : Shape C) : m ≤ ∑ i, ∑ j, C i j := by
  have a (i : Fin m) : 1 ≤ ∑ j, C i j := by
    obtain ⟨j,t⟩ := s.pos i
    exact t.trans_le (single_le_sum (f := C i) (fun _ _ => Nat.zero_le _) (mem_univ j))
  simpa using Finset.sum_le_sum (fun i (_ : i ∈ univ) => a i)

theorem Shape.total' (s : Shape C) : n ≤ ∑ i, ∑ j, C i j := by
  rw [Finset.sum_comm]
  exact s.reverse.total

variable [Finite V] [Finite W] [Finite K]

omit [Finite V] in
theorem Matches.slots (a : Matches R p q x₀ y₀ C) (h : Board R) (i : Fin m) :
    (∑ j, C i j) + Nat.card (Tip R q (x₀ i)) = 3 := by
  simpa only [a.cell] using h.slots a.right (x₀ i)

theorem Matches.shape (a : Matches R p q x₀ y₀ C) (d : Paired R p q) (h : Board R)
    (o : Odd (Nat.card K)) (s : Nat.card K < Nat.card V) : Shape C := by
  refine ⟨fun i => Nat.le.intro (a.slots h i),fun j => Nat.le.intro ((a.turn d).slots h.turn j),?_,?_,?_⟩
  · intro i
    simpa only [a.cell] using d.next_row h o s a.right (x₀ i)
  · intro j
    simpa only [(a.turn d).cell,flip] using d.turn.next_row h.turn o (h.equal ▸ s) a.left (y₀ j)
  intro f g w
  exact d.trunk_link h o s a.left a.right f g (by simpa only [a.cell])

theorem Matches.total (a : Matches R p q x₀ y₀ C) (d : Paired R p q) (h : Board R)
    (o : Odd (Nat.card K)) (s : Nat.card K < Nat.card V) :
    (∑ i, ∑ j, C i j) * Nat.card K + 3 * Nat.card V = 3 * (m+n) * Nat.card K := by
  simpa only [a.cell,Nat.card_fin] using d.core_count h o s a.left a.right

end Flags.Cubic

end
end Xu
