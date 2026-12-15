import XuGraph.Chapter07.GrayEdgeFollows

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
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}

theorem Paired.rebase (d : Paired R p q) (g t : K) (x : V) (a : W) :
    weight R q (p g x) (q t a) = weight R q x a := by
  apply Nat.card_congr
  refine Equiv.subtypeEquiv ((Equiv.mulRight t).trans (Equiv.mulLeft g⁻¹)) (fun b => ?_)
  change R (p g x) (q b (q t a)) ↔ R x (q (g⁻¹ * (b*t)) a)
  simpa using d.shift g (b*t) x a

theorem Matches.rebase (w : Matches R p q x₀ y₀ C) (d : Paired R p q)
    (l : Fin m → K) (r : Fin n → K) :
    Matches R p q (fun i => p (l i) (x₀ i)) (fun j => q (r j) (y₀ j)) C :=
  ⟨w.left.translate l,w.right.translate r,fun i j => (d.rebase _ _ _ _).trans (w.cell i j)⟩

abbrev Places (m n : ℕ) := List (Fin m × Fin n)

def leafOrder (C : Fin m → Fin n → ℕ) : Places m n → Bool
  | [] => true
  | (i,j)::t => 0 < C i j && (t.all (·.1 != i) || t.all (·.2 != j)) && leafOrder C t

theorem Fits.normalize [Finite K] (a : Fits R p q C) (d : Paired R p q)
    {t : Places m n} (z : leafOrder C t = true) :
    ∃ v w, Matches R p q v w C ∧ ∀ b ∈ t, R (v b.1) (w b.2) := by
  induction t with
  | nil =>
    obtain ⟨v,w,b⟩ := a
    exact ⟨v,w,b,by simp⟩
  | cons b t ih =>
    rcases b with ⟨i,j⟩
    simp only [leafOrder,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,List.all_eq_true,
      bne_iff_ne] at z
    obtain ⟨⟨u,l⟩,k⟩ := z
    obtain ⟨v,w,c,r⟩ := ih k
    rw [← c.cell i j] at u
    obtain ⟨g,m⟩ := weight_pos.mp u
    rcases l with f|f
    · refine ⟨_,_,c.rebase d (Function.update (fun _ => 1) i g⁻¹) (fun _ => 1),?_⟩
      intro b a
      rcases List.mem_cons.mp a with rfl|a
      · simpa using (d.act g⁻¹ _ _).mp m
      simpa [Function.update_of_ne (f _ a)] using r b a
    refine ⟨_,_,c.rebase d (fun _ => 1) (Function.update (fun _ => 1) j g),?_⟩
    intro b a
    rcases List.mem_cons.mp a with rfl|a
    · simpa using m
    simpa [Function.update_of_ne (f _ a)] using r b a

def Letter.chosen (t : Places m n) : Letter m n → Bool
  | .bond i j false => (i,j) ∈ t
  | _ => false

theorem Supply.chosen (r : Supply R p q x₀ y₀ C) {t : Places m n}
    (b : ∀ z ∈ t, R (x₀ z.1) (y₀ z.2)) (h : e.chosen t) : r.pitch e = 1 := by
  cases e with
  | east | west => contradiction
  | bond i j u =>
    cases u
    · exact r.first i j (b (i,j) (of_decide_eq_true h))
    contradiction

end Flags.Cubic

end
end Xu
