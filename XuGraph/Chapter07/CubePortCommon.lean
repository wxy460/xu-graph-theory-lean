import XuGraph.Chapter07.CubePortFigures

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def align (e f : W ≃ Fin n) : Equiv.Perm (Word n) :=
  Equiv.arrowCongr (e.symm.trans f) (Equiv.refl _)

omit [NeZero n] in
theorem change (e f : W ≃ Fin n) (v : Word n) (i : W) :
    align e f (flip (e i) v) = flip (f i) (align e f v) := by
  ext k
  obtain ⟨j,rfl⟩ := f.surjective k
  simp [align,Equiv.arrowCongr,flip]

omit [NeZero n] in
theorem common_numbering (s : H.Simple) (e f : W ≃ Fin n) :
    (linked (fun _ => e) H).Isomorphic (linked (fun _ => f) H) := by
  apply (UGraph.iso_iff
    (Replacement.simple _ _ (UGraph.asGraph_simple _).1 s).2
    (Replacement.simple _ _ (UGraph.asGraph_simple _).1 s).2).mpr
  refine ⟨(align e f).prodCongr (Equiv.refl _),fun ⟨v,i⟩ ⟨w,j⟩ => ?_⟩
  change (linked (fun _ => e) H).Adj (v,i) (w,j) ↔ (linked (fun _ => f) H).Adj (align e f v,i) (align e f w,j)
  rw [same_order,same_order,← change,(align e f).apply_eq_iff_eq,(align e f).apply_eq_iff_eq]

theorem corresponds : figure728.Isomorphic (HHC 2) :=
  common_numbering (UGraph.asGraph_simple _) _ _

theorem cube_counts :
    (CCC 0).order = 24 ∧ (CCC 0).size = 36 ∧ figure728.order = 64 ∧ figure728.size = 96 := by
  obtain ⟨_,_,a,b⟩ := ccc_facts 0
  have i := UGraph.regular_count _ a
  obtain ⟨_,_,_,c,d⟩ := six
  have j := UGraph.regular_count _ c
  rw [b] at i
  rw [d] at j
  exact ⟨b,by omega,d,by omega⟩

end Network

end CubeRoutes

end
end Xu
