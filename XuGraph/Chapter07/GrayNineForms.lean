import XuGraph.Chapter07.GrayOrderRows

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}

def OneCell (t : ℕ) : Fin 1 → Fin 1 → ℕ := fun _ _ => t
def Fork : Fin 2 → Fin 1 → ℕ := fun _ _ => 1

def NineForms (R : V → W → Prop) (p : K →* Equiv.Perm V) (q : K →* Equiv.Perm W) (n : ℕ) :=
  (n = 12 ∧ Fits R p q (OneCell 2)) ∨ (n = 15 ∧ Fits R p q (OneCell 1)) ∨
  (n = 21 ∧ (Both R p q Fork ∨ Both R p q (Box 2 1 0 2) ∨ Fits R p q (Box 2 1 1 1))) ∨
  (n = 24 ∧ (Fits R p q (Box 1 1 1 1) ∨ Both R p q (Box 2 1 0 1) ∨ Fits R p q (Box 2 1 1 0)))

theorem Matches.fork {B : Fin 2 → Fin 1 → ℕ}
    {l : Fin 2 → V} {r : Fin 1 → W} (a : Matches R p q l r B)
    (s : Shape B) (t : (∑ i, ∑ j, B i j) = 2) : Fits R p q Fork := by
  have w (i : Fin 2) : 0 < B i 0 := by
    obtain ⟨j,e⟩ := s.pos i
    rwa [Subsingleton.elim j 0] at e
  simp [Fin.sum_univ_two] at t
  have b : B = Fork := by
    have := w 0
    have := w 1
    funext i j
    rw [Subsingleton.elim j 0]
    fin_cases i <;> unfold Fork <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega
  exact b ▸ a.fits

theorem Matches.asBox {A : Fin 2 → Fin 2 → ℕ} {l : Fin 2 → V} {r : Fin 2 → W}
    (z : Matches R p q l r A) {a b c d : ℕ}
    (w : A 0 0 = a ∧ A 0 1 = b ∧ A 1 0 = c ∧ A 1 1 = d) : Fits R p q (Box a b c d) :=
  box_eq w ▸ z.fits

theorem Matches.mirror {A : Fin 2 → Fin 2 → ℕ} {l : Fin 2 → V} {r : Fin 2 → W}
    (z : Matches R p q l r A) (d : Paired R p q) (u : ℕ)
    (w : A 0 0 = 2 ∧ A 0 1 + A 1 0 = 1 ∧ A 1 1 = u) : Both R p q (Box 2 1 0 u) := by
  by_cases h : A 0 1 = 1
  · exact .inl (z.asBox (by omega))
  exact .inr ((z.turn d).asBox (by unfold flip; omega))

variable [Finite V] [Finite W] [Finite K]

theorem Matches.nineBox {A : Fin 2 → Fin 2 → ℕ} {l : Fin 2 → V} {r : Fin 2 → W}
    (z : Matches R p q l r A) (d : Paired R p q) (h : Board R) (k : Nat.card K = 9)
    (i : Nat.card V = 21 ∨ Nat.card V = 24) : NineForms R p q (Nat.card V) := by
  obtain ⟨B,⟨x,y,t⟩,m⟩ := z.maximize (fun A => A 0 0)
  have o : Odd (Nat.card K) := by rw [k];decide
  have s : Nat.card K < Nat.card V := by omega
  have u := t.shape d h o s
  have a := t.total d h o s
  rw [k] at a
  simp only [Fin.sum_univ_two] at a
  have v := u.two (by decide) 0 0
  have c := u.connected2
  have b := u.row 0
  have e := u.col 0
  rw [Fin.sum_univ_two] at b e
  have j := m.corner 0 1
  have j' := m.corner 1 0
  have j'' := m.corner 1 1
  rcases i with i|i
  · refine .inr (.inr (.inl ⟨i,.inr ?_⟩))
    by_cases f : B 1 1 = 2
    · exact .inl (t.mirror d 2 (by omega))
    exact .inr (t.asBox (by omega))
  refine .inr (.inr (.inr ⟨i,?_⟩))
  by_cases f : B 0 0 = 1
  · exact .inl (t.asBox (by omega))
  right
  by_cases g : B 1 1 = 1
  · exact .inl (t.mirror d 1 (by omega))
  exact .inr (t.asBox (by omega))

theorem Paired.nine_forms (d : Paired R p q) (h : Board R) (k : Nat.card K = 9)
    (b : Nat.card V = 12 ∨ Nat.card V = 15 ∨ Nat.card V = 21 ∨ Nat.card V = 24) :
    NineForms R p q (Nat.card V) := by
  obtain ⟨m,u,l⟩ := trunks p
  obtain ⟨n,v,r⟩ := trunks q
  let A (i : Fin m) (j : Fin n) := weight R q (u i) (v j)
  have z : Matches R p q u v A := l.matches r
  have o : Odd (Nat.card K) := by rw [k];decide
  have s : Nat.card K < Nat.card V := by omega
  have t := z.total d h o s
  rw [k] at t
  have j := (z.shape d h o s).total
  have e := (z.shape d h o s).total'
  have c := l.size
  have a := r.size
  rw [Nat.card_fin,k] at c a
  rw [← h.equal] at a
  have w : (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 2) ∨ (m = 2 ∧ n = 2) := by omega
  rcases w with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp at t
    have f (i : ℕ) (g : A 0 0 = i) : Fits R p q (OneCell i) := by
      have y : A = OneCell i := by
        funext u v
        rw [Subsingleton.elim u 0,Subsingleton.elim v 0]
        exact g
      exact y ▸ z.fits
    by_cases i : Nat.card V = 12
    · exact .inl ⟨i,f 2 (by omega)⟩
    exact .inr (.inl ⟨by omega,f 1 (by omega)⟩)
  · exact .inr (.inr (.inl ⟨by omega,.inl (.inl (z.fork (z.shape d h o s) (by omega)))⟩))
  · exact .inr (.inr (.inl ⟨by omega,.inl (.inr ((z.turn d).fork (z.shape d h o s).reverse
      (by rw [Finset.sum_comm];unfold flip;omega)))⟩))
  exact z.nineBox d h k (by omega)

end Flags.Cubic

end
end Xu
