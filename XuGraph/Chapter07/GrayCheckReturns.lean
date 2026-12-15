import XuGraph.Chapter07.GrayReturns

namespace Xu
open Finset
section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {x₀ : Fin m → V} {y₀ : Fin n → W} {C : Fin m → Fin n → ℕ}
variable {I : Type}
variable {r : Supply R p q x₀ y₀ C} {e f : Letter m n} {g u : K}
variable {P : Layout I m n} {s : Bool}
variable {J : Type} {H : Type} [Group H] {w : Wiring I m n} {α : K ≃* H} {f₀ : I → K} {f₁ : I → H}
variable {N : ℕ} {W₀ : Wiring (Fin N) m n} {pool : Kind → List K}

def everyRow {K : Type} : List (List K) → (List K → Bool) → Bool
  | [], u => u []
  | r::t, u => r.all (fun a => everyRow t (fun s => u (a::s)))

theorem everyRow_spec {K : Type} (p : Fin N → List K) (f : Fin N → K)
    (b : ∀ i, f i ∈ p i) (u : List K → Bool) (a : everyRow (List.ofFn p) u = true) :
    u (List.ofFn f) = true := by
  induction N generalizing u with
  | zero => simpa [everyRow] using a
  | succ n ih =>
    rw [List.ofFn_succ,everyRow,List.all_eq_true] at a
    rw [List.ofFn_succ]
    exact ih (p ∘ Fin.succ) (f ∘ Fin.succ) (fun i => b i.succ) _ (a _ (b 0))

def unpack (l : List K) (i : Fin N) : K := l.getD i.val 1

theorem unpack_fn (f : Fin N → K) : unpack (List.ofFn f) = f := by
  funext i
  simp [unpack,List.getD_eq_getElem?_getD]

abbrev Duel (I : Type) := ℕ × I × I

def clashes [DecidableEq I] [DecidableEq K] (P : Layout I m n) (tests : List (Duel I))
    (f : I → K) : Bool := tests.any (fun (r,i,j) =>
  decide (Layout.amplitude f (P.paths r false i i) ≠ Layout.amplitude f (P.paths r false j j)))

theorem no_clash [Finite V] [Finite W] [DecidableEq I] [DecidableEq K] (h : Board R)
    (t : Plays R (P.moves f₀)) (tests : List (Duel I)) :
    clashes P tests f₀ = false := by
  rw [clashes,List.any_eq_false]
  rintro ⟨r,i,j⟩ _
  simp [Layout.same t h r i j]

def runTest [DecidableEq K] (w : Wiring (Fin N) m n) (pool : Kind → List K)
    (tests : List (Duel (Fin N))) (keep : List (List K)) := everyRow (List.ofFn (pool ∘ w.code))
      (fun l => clashes w.toLayout tests (unpack l) || decide (l ∈ keep))

theorem runTest_spec [DecidableEq K] [Finite V] [Finite W] (h : Board R) (z : W₀.Sound C)
    (s : Choices pool) (k : Wiring.Realized R W₀ K)
    {tests : List (Duel (Fin N))} {keep : List (List K)}
    (b : runTest W₀ pool tests keep = true) : ∃ l ∈ keep, Plays R (W₀.moves (unpack l)) := by
  obtain ⟨f,a,t⟩ := k
  obtain ⟨g,u,v⟩ := s.select z a t
  have e := everyRow_spec (pool ∘ W₀.code) g u _ b
  simp only [unpack_fn,no_clash h v,Bool.false_or,decide_eq_true_eq] at e
  exact ⟨_,e,by rwa [unpack_fn]⟩

theorem no_survivor [DecidableEq K] (z : W₀.Sound C) (s : Choices pool)
    {tests : List (Duel (Fin N))} (b : runTest W₀ pool tests [] = true) : W₀.Excluded K := by
  intro V W _ _ R h a
  obtain ⟨_,e,_⟩ := runTest_spec h z s a b
  contradiction

end Flags.Cubic

end
end Xu
