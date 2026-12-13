import XuGraph.Chapter07.PointGroup
import XuGraph.Chapter01.PermutationMatrices

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

def PermSimilar [Fintype V] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V ℕ) (B : Matrix W W ℕ) :=
  ∃ p : V ≃ W, permMatrix ℕ p.symm * A * permMatrix ℕ p = B

theorem perm_similar_iff [Fintype V] [DecidableEq V] [DecidableEq W]
    (A : Matrix V V ℕ) (B : Matrix W W ℕ) :
    PermSimilar A B ↔ ∃ p : V ≃ W, ∀ x y, A x y = B (p x) (p y) := by
  apply exists_congr
  intro p
  refine ⟨fun e x y => ?_,permute_eq _ _ _ _⟩
  rw [← e,perm_right,perm_left,p.symm_apply_apply,p.symm_apply_apply]

theorem perm_commute_iff [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) (p : Equiv.Perm V) :
    Commute (permMatrix ℕ p) A ↔ ∀ x y, A x y = A (p x) (p y) := by
  constructor
  · intro h x y
    have t := congrArg (fun M : Matrix V V ℕ => M x (p y)) h.eq
    dsimp only at t
    rwa [perm_left,perm_right,p.symm_apply_apply,eq_comm] at t
  intro h
  apply Matrix.ext
  intro x y
  rw [perm_left,perm_right,h x (p.symm y),p.apply_symm_apply]

variable {D : DGraph V E} {K : DGraph W F} [Fintype V] [Fintype E]
  [DecidableEq V] [DecidableEq W] [Fintype F]

theorem DGraph.iso_iff_similar (s : D.Simple) (t : K.Simple) :
    D.Isomorphic K ↔ PermSimilar D.adjMatrix K.adjMatrix := by
  rw [perm_similar_iff]
  refine ⟨fun ⟨p⟩ => ⟨p.vertex,p.adjacency⟩,?_⟩
  rintro ⟨p,h⟩
  apply (iso_iff s.2 t.2).mpr
  exact ⟨p,fun x y => by rw [← adj_pos,← adj_pos,h]⟩

theorem UGraph.iso_iff_similar (s : G.Simple) (t : H.Simple) :
    G.Isomorphic H ↔ PermSimilar G.adjMatrix H.adjMatrix := by
  rw [perm_similar_iff]
  refine ⟨fun ⟨p⟩ => ⟨p.vertex,p.adjacency⟩,?_⟩
  rintro ⟨p,h⟩
  apply (iso_iff s.2 t.2).mpr
  exact ⟨p,fun x y => by rw [← adj_pos,← adj_pos,h]⟩

theorem DGraph.mem_pointGroup (s : D.Simple) (p : Equiv.Perm V) :
    p ∈ D.pointGroup ↔ Commute (permMatrix ℕ p) D.adjMatrix := by
  rw [perm_commute_iff]
  constructor
  · intro h
    exact Iso.adjacency (D := D) (H := D) ⟨p,_,derived_ends s s h⟩
  intro h x y
  rw [← adj_pos,← adj_pos,h]

theorem UGraph.mem_pointGroup (s : G.Simple) (p : Equiv.Perm V) :
    p ∈ G.pointGroup ↔ Commute (permMatrix ℕ p) G.adjMatrix := by
  rw [perm_commute_iff]
  constructor
  · intro h
    obtain ⟨e,h'⟩ := lift_edges (pairMap p) s.2 s.2
      (fun z => Sym2.inductionOn z (fun x y => h x y))
    exact Iso.adjacency (G := G) (H := G) ⟨p,e,h'⟩
  intro h x y
  rw [← adj_pos,← adj_pos,h]

end
end Xu
