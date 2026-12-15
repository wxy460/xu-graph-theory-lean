import XuGraph.Chapter07.GrayQuadRest

namespace Xu
open Finset
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
variable {K : Type} [Group K] {p : K →* Equiv.Perm V} {q : K →* Equiv.Perm W}
variable {C : Quad}

def grid0 : Quad := ![![1,1,1,0],![1,0,1,1],![1,1,0,1],![0,1,1,1]]
def grid1 : Quad := ![![2,1,0,0],![1,0,1,1],![0,1,1,1],![0,1,1,1]]
def grid2 : Quad := ![![2,1,0,0],![1,0,1,1],![0,1,2,0],![0,1,0,2]]
def grid3 : Quad := ![![2,1,0,0],![1,0,2,0],![0,2,0,1],![0,0,1,2]]
def grid4 : Quad := ![![2,1,0,0],![1,1,1,0],![0,1,0,2],![0,0,2,1]]
def grid5 : Quad := ![![2,1,0,0],![1,1,1,0],![0,1,1,1],![0,0,1,2]]
def grid6 : Quad := ![![2,1,0,0],![1,0,1,1],![0,2,1,0],![0,0,1,2]]
def grid7 : Quad := ![![2,1,0,0],![1,0,2,0],![0,1,1,1],![0,1,0,2]]

theorem full_if {A : Quad} (r : ∀ i, A i 0 + A i 1 + A i 2 + A i 3 = 3)
    (t : ∀ j, A 0 j + A 1 j + A 2 j + A 3 j = 3) : Full A := by
  constructor
  · intro i; simpa [Fin.sum_univ_succ,add_assoc] using r i
  intro j
  simpa [Fin.sum_univ_succ,add_assoc] using t j

theorem corners0 (k : Corners C 1 0 1 1 0) (u : Full C) :
    C = grid0 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners1 (k : Corners C 2 0 1 1 1) (u : Full C) :
    C = grid1 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners2 (k : Corners C 2 0 1 1 2) (u : Full C) :
    C = grid2 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners3 (k : Corners C 2 0 2 2 0) (u : Full C) :
    C = grid3 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners4 (k : Corners C 2 1 1 1 0) (u : Full C) :
    C = grid4 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners5 (k : Corners C 2 1 1 1 1) (u : Full C) :
    C = grid5 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners6 (k : Corners C 2 0 1 2 1) (u : Full C) :
    C = grid6 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem corners7 (k : Corners C 2 0 2 1 1) (u : Full C) :
    C = grid7 :=
  k.eq u (by unfold Corners;decide +kernel) (full_if (by decide +kernel) (by decide +kernel))

theorem eight_grids (h : Fore C) (s : Shape C) (t : Full C) :
    C = grid0 ∨ C = grid1 ∨ C = grid2 ∨ C = grid3 ∨ C = grid4 ∨ C = grid5 ∨ C = grid6 ∨ C = grid7 := by
  by_cases i : C 0 0 = 1
  · exact .inl (corners0 (h.unit s t i) t)
  have v : C 0 0 = 2 := by have := h.first s t; omega
  obtain ⟨k,e⟩ := h.double s t v
  rcases e with e|e|e|e|e|e|e
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inl (corners1 k t))
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inr (.inl (corners2 k t)))
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inr (.inr (.inl (corners3 k t))))
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inr (.inr (.inr (.inl (corners4 k t)))))
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inr (.inr (.inr (.inr (.inl (corners5 k t))))))
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (corners6 k t)))))))
  · rw [e.1,e.2.1,e.2.2.1,e.2.2.2] at k
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (corners7 k t)))))))

end Flags.Cubic

end
end Xu
