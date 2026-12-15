import XuGraph.Chapter07.GrayQuadCorners

namespace Xu
open Finset
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {C : Quad}

def Keys (a b d e : ℕ) :=
    (a = 0 ∧ b = 1 ∧ d = 1 ∧ e = 1) ∨
    (a = 0 ∧ b = 1 ∧ d = 1 ∧ e = 2) ∨
    (a = 0 ∧ b = 2 ∧ d = 2 ∧ e = 0) ∨
    (a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 0) ∨
    (a = 1 ∧ b = 1 ∧ d = 1 ∧ e = 1) ∨
    (a = 0 ∧ b = 1 ∧ d = 2 ∧ e = 1) ∨
    (a = 0 ∧ b = 2 ∧ d = 1 ∧ e = 1)

set_option synthInstance.maxSize 512 in
theorem grid_cases : ∀ (x : Fin 2) (y z u : Fin 3),
    let a := x.val
    let b := y.val
    let d := z.val
    let e := u.val
    let c := 2-(a+b)
    let g := 2-(a+d)
    let f := 3-(d+e)
    let h := 3-(b+e)
    let i := 3-(g+h)
    a+b ≤ 2 → a+d ≤ 2 → d+e ≤ 3 → b+e ≤ 3 → g+h ≤ 3 → i ≤ 2 →
    b ≥ c → (b=c → e ≥ f) → d ≥ g → (d=g → e ≥ h) → Keys a b d e := by
  dsimp only [Keys]
  decide +kernel

theorem Fore.double (h : Fore C) (s : Shape C) (t : Full C) (i : C 0 0 = 2) :
    Corners C 2 (C 1 1) (C 1 2) (C 2 1) (C 2 2) ∧ Keys (C 1 1) (C 1 2) (C 2 1) (C 2 2) := by
  obtain ⟨_,w,x,_⟩ := (h.first s t).resolve_left (by omega)
  have r := (h.reverse.first s.reverse t.reverse).resolve_left (by unfold flip;omega)
  unfold flip at r
  obtain ⟨_,y,z,_⟩ := r
  refine ⟨⟨i,w,by omega,y,rfl,rfl,by omega,rfl,rfl⟩,?_⟩
  have c := t.expand 1
  have f := t.expand 2
  have g := t.reverse.expand 1
  have j := t.reverse.expand 2
  have k := t.reverse.expand 3
  have v := t.expand 3
  have b := h.sorted s
  have m := h.reverse.sorted s.reverse
  unfold flip at g j k m
  have a := h.break s t i
  have e := s.two (by decide)
  have qa := grid_cases ⟨C 1 1,by omega⟩ ⟨C 1 2,Nat.lt_succ_of_le (e 1 2)⟩ ⟨C 2 1,Nat.lt_succ_of_le (e 2 1)⟩ ⟨C 2 2,Nat.lt_succ_of_le (e 2 2)⟩
  dsimp only at qa
  have H := e 3 3
  have D := t.expand 0
  have F := t.reverse.expand 0
  unfold flip at F
  rw [show 2-(C 1 1+C 1 2) = C 1 3 by omega,show 2-(C 1 1+C 2 1) = C 3 1 by omega,
    show 3-(C 2 1+C 2 2) = C 2 3 by omega,show 3-(C 1 2+C 2 2) = C 3 2 by omega,
    show 3-(C 3 1+C 3 2) = C 3 3 by omega] at qa
  apply qa <;> clear qa <;> omega

end Flags.Cubic

end
end Xu
