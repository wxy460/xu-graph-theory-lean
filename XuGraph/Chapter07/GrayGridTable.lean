import XuGraph.Chapter07.GrayFrames

namespace Xu
open Finset
section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}

structure OrbitGrid where
  half : ℕ
  group : ℕ
  weights : List (List ℕ)

def encodeGrid (h g : ℕ) (A : Fin m → Fin n → ℕ) : OrbitGrid :=
  ⟨h,g,List.ofFn (fun i => List.ofFn (A i))⟩

def grids : List OrbitGrid := [
  encodeGrid 12 9 (OneCell 2),
  encodeGrid 15 9 (OneCell 1),
  encodeGrid 21 9 (Fork),
  encodeGrid 21 9 (Box 2 1 0 2),
  encodeGrid 21 9 (Box 2 1 1 1),
  encodeGrid 24 9 (Box 1 1 1 1),
  encodeGrid 24 9 (Box 2 1 0 1),
  encodeGrid 24 9 (Box 2 1 1 0),
  encodeGrid 20 5 grid0,
  encodeGrid 20 5 grid1,
  encodeGrid 20 5 grid2,
  encodeGrid 20 5 grid3,
  encodeGrid 20 5 grid4,
  encodeGrid 20 5 grid5]

def OrbitGrid.sumOk (x : OrbitGrid) : Bool :=
  let A := x.weights
  let m := A.length
  let n := A.transpose.length
  let b := A.flatten.sum
  let ok := fun r : List ℕ => 1 ≤ r.sum && r.sum ≤ 3
  A.all (fun r => r.length == n && ok r) && A.transpose.all ok &&
    x.group*b + x.half*3 == 3*(m+n)*x.group &&
    (x.group == 9 || x.group == 5 && m == 4 && n == 4 && b == 12)

theorem grids_checked : grids.length = 14 ∧ grids.all OrbitGrid.sumOk = true ∧
    (grids.map OrbitGrid.half).count 12 = 1 ∧ (grids.map OrbitGrid.half).count 15 = 1 ∧
    (grids.map OrbitGrid.half).count 20 = 6 ∧ (grids.map OrbitGrid.half).count 21 = 3 ∧
    (grids.map OrbitGrid.half).count 24 = 3 := by decide +kernel

def Listed (R : V → W → Prop) {K : Type} [Group K] (p : K →* Equiv.Perm V)
    (q : K →* Equiv.Perm W) (half group : ℕ) :=
  ∃ m n, ∃ A : Fin m → Fin n → ℕ, encodeGrid half group A ∈ grids ∧ Both R p q A

theorem listed {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
    {g l : ℕ} {A : Fin m → Fin n → ℕ}
    (h : Both R p q A) (j : encodeGrid l g A ∈ grids) : Listed R p q l g :=
  ⟨m,n,A,j,h⟩

theorem Board.listed [Finite V] [Finite W] (h : Board R) (b : Nat.card V < 27) :
    ∃ U : Subgroup (motion R), Listed R ((L R).comp U.subtype) ((T R).comp U.subtype)
      (Nat.card V) (Nat.card U) := by
  obtain ⟨U,e⟩ := h.frames b
  refine ⟨U,?_⟩
  rcases e with ⟨g,w⟩|⟨g,n,w⟩
  · rw [g]
    rcases w with ⟨r,v⟩|⟨r,v⟩|⟨r,v|v|v⟩|⟨r,v|v|v⟩ <;> rw [r]
    · exact Xu.Flags.Cubic.listed (.inl v) (by simp [grids])
    · exact Xu.Flags.Cubic.listed (.inl v) (by simp [grids])
    · exact Xu.Flags.Cubic.listed v (by simp [grids])
    · exact Xu.Flags.Cubic.listed v (by simp [grids])
    · exact Xu.Flags.Cubic.listed (.inl v) (by simp [grids])
    · exact Xu.Flags.Cubic.listed (.inl v) (by simp [grids])
    · exact Xu.Flags.Cubic.listed v (by simp [grids])
    exact Xu.Flags.Cubic.listed (.inl v) (by simp [grids])
  rw [g,n]
  rcases w with v|v|v|v|v|v <;> exact Xu.Flags.Cubic.listed (.inl v) (by simp [grids])

end Flags.Cubic

end
end Xu
