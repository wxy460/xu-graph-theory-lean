import XuGraph.Chapter07.GrayCheckReturns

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

def choicesAt [DecidableEq I] (w : Wiring I m n) (pool : Kind → List K)
    (x : I) (v : K) (i : I) :=
  if i = x then match w.code i with
    | .extra | .locked => [1,v]
    | .branch | .twin => [v]
  else pool (w.code i)

theorem Anchor.choose_map [DecidableEq I] {v : K} (k : Anchor v) (u : w.Admits f₀)
    (pool : Kind → List K) (x : I) :
    ∃ α : K ≃* K, α (f₀ x) ∈ choicesAt w pool x v x := by
  by_cases b : f₀ x = 1
  · refine ⟨MulEquiv.refl _,?_⟩
    have t := u x
    rw [b] at t
    cases e : w.code x <;> rw [e] at t <;> simp [choicesAt,e,b,Kind.allows] at t ⊢
  obtain ⟨α,c⟩ := k _ b
  exact ⟨α,by cases e : w.code x <;> simp [choicesAt,e,c]⟩

theorem Anchor.pick [DecidableEq I] {v : K} (k : Anchor v) (z : w.Sound C)
    (b : Choices pool) (x : I) (a : Wiring.Realized R w K) :
    ∃ f, (∀ i, f i ∈ choicesAt w pool x v i) ∧ Plays R (w.moves f) := by
  obtain ⟨g,u,p⟩ := a
  obtain ⟨α,t⟩ := k.choose_map u pool x
  choose l r c using fun i => b _ _ (u.transfer α i)
  let f := Function.update l x (α (g x))
  have y : Compatible w α g f := by
    intro i
    by_cases h : i = x
    · exact .inl (by simp [f,h])
    rw [show f i = l i by simp [f,h]]
    exact (c i).imp_right fun a => ⟨Letter.branch_eq a.1,a.2⟩
  refine ⟨f,fun i => ?_,y.plays z p⟩
  by_cases h : i = x
  · simpa only [h,f,Function.update_self] using t
  simpa [f,h,choicesAt] using r i

def trial [DecidableEq K] (w : Wiring (Fin N) m n) (pool : Kind → List K) (x : Fin N)
    (v : K) (tests : List (Duel (Fin N))) (keep : List (List K)) :=
  everyRow (List.ofFn (choicesAt w pool x v))
    (fun l => clashes w.toLayout tests (unpack l) || decide (l ∈ keep))

theorem Anchor.survive [DecidableEq K] [Finite V] [Finite W] {v : K}
    (k : Anchor v) (h : Board R) (z : W₀.Sound C) (s : Choices pool)
    (a : Wiring.Realized R W₀ K) {x : Fin N}
    {tests : List (Duel (Fin N))} {keep : List (List K)}
    (b : trial W₀ pool x v tests keep = true) : ∃ l ∈ keep, Plays R (W₀.moves (unpack l)) := by
  obtain ⟨g,u,t⟩ := k.pick z s x a
  have e := everyRow_spec (choicesAt W₀ pool x v) g u _ b
  simp only [unpack_fn,no_clash h t,Bool.false_or,decide_eq_true_eq] at e
  exact ⟨_,e,by rwa [unpack_fn]⟩

theorem Anchor.reject [DecidableEq K] {v : K} (k : Anchor v) (z : W₀.Sound C)
    (s : Choices pool) {x : Fin N} {tests : List (Duel (Fin N))}
    (b : trial W₀ pool x v tests [] = true) : W₀.Excluded K := by
  intro V W _ _ R h a
  obtain ⟨_,u,_⟩ := k.survive h z s a b
  contradiction

theorem five_anchor : Anchor (Multiplicative.ofAdd 1 : Phase 5) :=
  cyclic_anchor (by decide)

end Flags.Cubic

end
end Xu
