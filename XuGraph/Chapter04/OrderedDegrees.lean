import XuGraph.Chapter04.SeparatedSides

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {k n : ℕ}

theorem ordered_bound (f : V → ℕ) (e : Fin n ≃ V) (sorted : Monotone (fun t => f (e t)))
    {X : Finset V} {i : Fin n} (l : i.val < X.card) {t : ℕ} (m : ∀ x ∈ X, f x ≤ t) :
    f (e i) ≤ t := by
  by_contra! h
  have r (x : X) : (e.symm x).val < i.val := by
    by_contra! u
    have a : f (e i) ≤ f x := by simpa using sorted (show i ≤ e.symm x from u)
    exact h.not_ge (a.trans (m x x.property))
  let g : X → Fin i.val := fun x => ⟨_,r x⟩
  have w := Fintype.card_le_of_injective g (fun x y p =>
    Subtype.ext (e.symm.injective (Fin.ext (congrArg (@Fin.val i.val) p))))
  rw [Fintype.card_fin,Fintype.card_coe] at w
  exact l.not_ge w

namespace DGraph
variable (D : DGraph V E) [Fintype V] [Fintype E] [DecidableEq V]

theorem boesch (s : D.Simple) (p : 1 ≤ k) (b : k ≤ D.order - 1)
    (e : Fin D.order ≃ V) (sorted : Monotone (fun i => D.lesser (e i)))
    (test : ∀ i : Fin D.order, i.val + 1 ≤ (D.order - k + 1) / 2 →
      D.lesser (e i) ≤ k + (i.val + 1) - 2 →
      D.order - (i.val + 1) ≤ D.lesser (e ⟨D.order-k,by omega⟩)) :
    D.KConnected k := by
  apply (Chain.gap_criterion b).mpr
  intro A B g
  change A.card + B.card + k ≤ D.order
  by_contra! h
  obtain ⟨a,c⟩ := D.side_bounds s g
  let m := min (min A.card B.card) ((D.order - k + 1) / 2)
  have t := card_pos.mpr g.left
  have u := card_pos.mpr g.right
  have w : 1 ≤ m ∧ m ≤ A.card ∧ m ≤ B.card ∧ m ≤ (D.order - k + 1)/2 := by
    unfold m
    omega
  let i : Fin D.order := ⟨m-1,by omega⟩
  have r : i.val + 1 = m := by change m - 1 + 1 = m; omega
  have small : D.lesser (e i) ≤ k + (i.val + 1) - 2 := by
    rcases le_total A.card B.card with l|l
    · apply ordered_bound _ e sorted (X := A) (by omega)
      intro x j
      have := a x j
      unfold m at r
      omega
    apply ordered_bound _ e sorted (X := B) (by omega)
    intro y j
    have := c y j
    unfold m at r
    omega
  let j : Fin D.order := ⟨D.order-k,by omega⟩
  have high : D.order - (i.val+1) ≤ D.lesser (e j) := test i (by omega) small
  have low : D.lesser (e j) ≤ D.order - (i.val+1) - 1 := by
    apply ordered_bound _ e sorted (X := A ∪ B)
    · rw [card_union_of_disjoint g.disjoint]
      change D.order-k < _
      omega
    intro x l
    rcases mem_union.mp l with q|q
    · have := a x q
      omega
    have := c x q
    omega
  omega

end DGraph

theorem UGraph.bondy (G : UGraph V E) [Fintype V] [Fintype E] [DecidableEq V]
    (s : G.Simple) (p : 1 ≤ k) (b : k ≤ G.order - 1)
    (e : Fin G.order ≃ V) (sorted : Monotone (fun i => G.degree (e i)))
    (test : ∀ i : Fin G.order, i.val + 1 ≤ (G.order - k + 1) / 2 →
      G.degree (e i) ≤ k + (i.val + 1) - 2 →
      G.order - (i.val + 1) ≤ G.degree (e ⟨G.order-k,by omega⟩)) : G.KConnected k := by
  have f : G.symmetric.lesser = G.degree := by
    ext x
    rw [DGraph.lesser,(G.symmetric_degrees x).1,(G.symmetric_degrees x).2,min_self]
  rw [UGraph.KConnected,← G.symmetric_vertex]
  exact G.symmetric.boesch (G.symmetric_simple s) p b e (by rw [f];exact sorted) (by rw [f];exact test)

end Xu
