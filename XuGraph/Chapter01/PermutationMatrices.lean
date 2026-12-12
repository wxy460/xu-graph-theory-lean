import XuGraph.Chapter01.MatrixDegrees

namespace Xu
open Matrix

section
variable {V W I J : Type*} {K : Type*} [Semiring K]

def permMatrix (K : Type*) [Semiring K] [DecidableEq W] (e : V ≃ W) : Matrix V W K :=
  Matrix.of fun i j => if e i = j then 1 else 0

theorem perm_left [Fintype V] [DecidableEq V] (e : W ≃ V) (M : Matrix V I K) (i : W) (j : I) :
    (permMatrix K e * M) i j = M (e i) j := by
  simp [mul_apply,permMatrix,ite_mul]

theorem perm_right [Fintype V] [DecidableEq W] (e : V ≃ W) (M : Matrix I V K) (i : I) (j : W) :
    (M * permMatrix K e) i j = M i (e.symm j) := by
  rw [mul_apply,Finset.sum_eq_single_of_mem (e.symm j) (Finset.mem_univ _)]
  · simp [permMatrix]
  intro u _ ne
  have h : e u ≠ j := fun a => ne (e.apply_eq_iff_eq_symm_apply.mp a)
  simp [permMatrix,h]

theorem perm_inverse [Fintype V] [DecidableEq V] [DecidableEq W] (e : W ≃ V) :
    permMatrix K e * permMatrix K e.symm = 1 := by
  ext i j
  rw [perm_left]
  simp [permMatrix,one_apply]

theorem permute_eq [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq J]
    (e : V ≃ W) (f : I ≃ J) (M : Matrix V I K) (N : Matrix W J K)
    (h : ∀ i j, M i j = N (e i) (f j)) :
    permMatrix K e.symm * M * permMatrix K f = N := by
  ext i j
  rw [perm_right,perm_left,h,e.apply_symm_apply,f.apply_symm_apply]

end

variable {V W E F : Type*} [DecidableEq V] [DecidableEq W] [Fintype E] [Fintype F]

theorem DGraph.Iso.adjacency {D : DGraph V E} {H : DGraph W F} (p : D.Iso H) (x y : V) :
    D.adjMatrix x y = H.adjMatrix (p.vertex x) (p.vertex y) := by
  simp only [adjMatrix,of_apply]
  apply Fintype.sum_equiv p.edge
  intro e
  rw [p.map_ends]
  simp only [Equiv.apply_eq_iff_eq,tail,head,Prod.ext_iff]

theorem UGraph.Iso.adjacency {G : UGraph V E} {H : UGraph W F} (p : G.Iso H) (x y : V) :
    G.adjMatrix x y = H.adjMatrix (p.vertex x) (p.vertex y) := by
  simp only [adjMatrix,of_apply]
  apply Fintype.sum_equiv p.edge
  intro e
  rw [p.map_ends]
  induction G.ends e using Sym2.inductionOn with
  | _ u v =>
    simp only [Sym2.map_mk,Sym2.eq_iff,Equiv.apply_eq_iff_eq]

variable [Fintype V]

theorem DGraph.Iso.similar {D : DGraph V E} {H : DGraph W F} (p : D.Iso H) :
    permMatrix ℕ p.vertex.symm * D.adjMatrix * permMatrix ℕ p.vertex = H.adjMatrix :=
  permute_eq _ _ _ _ p.adjacency

theorem UGraph.Iso.similar {G : UGraph V E} {H : UGraph W F} (p : G.Iso H) :
    permMatrix ℕ p.vertex.symm * G.adjMatrix * permMatrix ℕ p.vertex = H.adjMatrix :=
  permute_eq _ _ _ _ p.adjacency

variable [DecidableEq F]

omit [Fintype F] in
theorem DGraph.Iso.incidence_equivalent {D : DGraph V E} {H : DGraph W F} (p : D.Iso H) :
    permMatrix ℤ p.vertex.symm * D.incidence * permMatrix ℤ p.edge = H.incidence := by
  apply permute_eq
  intro x e
  simp [incidence,tail,head,p.map_ends]
  split_ifs <;> rfl

omit [Fintype F] in
theorem UGraph.Iso.incidence_equivalent {G : UGraph V E} {H : UGraph W F} (p : G.Iso H) :
    permMatrix ℕ p.vertex.symm * G.incidence * permMatrix ℕ p.edge = H.incidence := by
  apply permute_eq
  intro x e
  simp only [incidence,of_apply,p.map_ends]
  induction G.ends e using Sym2.inductionOn with
  | _ u v => simp [Sym2.mem_iff]

end Xu
