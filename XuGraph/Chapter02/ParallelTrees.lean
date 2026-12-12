import XuGraph.Chapter02.MatrixTree

namespace Xu.UGraph
open Matrix Finset
variable {V E : Type*} (G : UGraph V E) (k : ℕ)

def parallelCopies : UGraph V (Fin k × E) := ⟨G.vertices,fun e => G.ends e.2⟩

theorem copies_connected : (G.parallelCopies k).Connected → G.Connected :=
  fun c x y => Relation.ReflTransGen.mono (r := (G.parallelCopies k).Adj)
    (fun _ _ ⟨e,h⟩ => ⟨e.2,h⟩) (c x y)

theorem connected_copies (p : 0 < k) (c : G.Connected) : (G.parallelCopies k).Connected :=
  fun x y => Relation.ReflTransGen.mono (r := G.Adj) (fun _ _ ⟨e,h⟩ => ⟨(⟨0,p⟩,e),h⟩) (c x y)

variable [Fintype E] [DecidableEq V]

theorem copies_laplace : (G.parallelCopies k).laplace = (k : ℤ) • G.laplace := by
  ext i j
  have d : (G.parallelCopies k).degree i = k * G.degree i := by
    simp [degree,parallelCopies,Fintype.sum_prod_type]
  have a : (G.parallelCopies k).adjMatrix i j = k * G.adjMatrix i j := by
    simp [adjMatrix,parallelCopies,Fintype.sum_prod_type]
    change (∑ _ : Fin k, G.adjMatrix i j) = k * G.adjMatrix i j
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  simp [laplace,diagonal_apply,d,a,mul_sub,mul_ite]

variable [Fintype V]

theorem copies_minor (i : V) :
    (Cofactor.minor (G.parallelCopies k).laplace i).det =
      (k : ℤ)^(G.order-1) * (Cofactor.minor G.laplace i).det := by
  have eq : Fintype.card (Cofactor.Rest i) = G.order - 1 := by
    have r := Fintype.card_subtype_compl (fun x => x = i)
    rw [Fintype.card_subtype_eq] at r
    exact r
  rw [G.copies_laplace]
  change ((k : ℤ) • Cofactor.minor G.laplace i).det = _
  rw [det_smul,eq]

omit [DecidableEq V] in
theorem parallel_trees :
    (G.parallelCopies k).treeCount = k^(G.order-1) * G.treeCount := by
  classical
  by_cases hc : (G.parallelCopies k).Connected
  · obtain ⟨i⟩ := G.vertices
    have e := G.copies_minor k i
    rw [minor_tree _ hc,G.minor_tree (G.copies_connected k hc)] at e
    exact_mod_cast e
  have z : (G.parallelCopies k).treeCount = 0 :=
    Nat.eq_zero_of_not_pos fun p => hc ((treeCount_pos _).mp p)
  rw [z]
  by_cases c : G.Connected
  · have k0 : k = 0 := Nat.eq_zero_of_not_pos fun p => hc (G.connected_copies k p c)
    have size : 1 < G.order := by
      by_contra! h
      haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp h
      exact hc fun x y => by rw [Subsingleton.elim x y]
    rw [k0,zero_pow (by omega : G.order-1 ≠ 0),zero_mul]
  have b : G.treeCount = 0 := Nat.eq_zero_of_not_pos fun p => c (G.treeCount_pos.mp p)
  rw [b,mul_zero]

end Xu.UGraph
