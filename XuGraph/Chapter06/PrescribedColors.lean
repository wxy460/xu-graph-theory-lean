import XuGraph.Chapter06.Brooks

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {m k : ℕ}

theorem minimum_order [Fintype V] (s : G.Simple) (h : G.HasChromaticNumber k)
    (a : 2 ≤ k) (b : G.order ≤ k) : G.Critical k := by
  have e := b.antisymm h.order_le
  rw [← e] at h a ⊢
  exact ((chi_order s).mp h).critical a

theorem small_complete (n : ℕ) : ∃ E : Type, ∃ G : UGraph (Fin (n+1)) E,
    Finite E ∧ G.Complete ∧ G.HasChromaticNumber (n+1) := by
  let H := (⊤ : SimpleGraph (Fin (n+1)))
  have t : (asGraph H).Complete :=
    ⟨asGraph_simple H,fun _ _ d => (asGraph_adj H _ _).mpr d⟩
  refine ⟨_,asGraph H,inferInstance,t,?_⟩
  simpa [order] using (chi_order t.1).mpr t

theorem pair_exception : ∃ E : Type, ∃ G : UGraph (Fin 3) E, Finite E ∧
    G.Critical 3 ∧ G.Simple ∧ ¬∃ z x y, G.BrooksPair z x y := by
  obtain ⟨E,G,f,t,_⟩ := small_complete 2
  have q : G.order = 3 := Fintype.card_fin _
  have u := t.critical (by omega)
  rw [q] at u
  exact ⟨E,G,f,u,t.1,fun ⟨_,x,y,p⟩ => p.2.2.2.1 (t.2 x y p.1)⟩

def cliqueLeaves (m k : ℕ) : SimpleGraph (Fin (m+1)) where
  Adj x y := x ≠ y ∧ (x = 0 ∨ y = 0 ∨ x.val < k ∧ y.val < k)
  symm := by rintro x y ⟨d,g⟩;exact ⟨d.symm,by tauto⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem prescribed_chi (a : 2 ≤ k) (b : k ≤ m) :
    (asGraph (cliqueLeaves m k)).HasChromaticNumber k := by
  let G := cliqueLeaves m k
  let f (v : Fin (m+1)) : Fin k := if t : v.val < k then ⟨v.val,t⟩ else ⟨1,by omega⟩
  have zero : f 0 = ⟨0,by omega⟩ := by simp [f,show 0 < k by omega]
  have pos (v : Fin (m+1)) (e : v ≠ 0) : f v ≠ f 0 := by
    rw [zero]
    intro g
    have t := congrArg Fin.val g
    unfold f at t
    split at t <;> simp only at t
    · exact e (Fin.ext t)
    omega
  refine ⟨⟨f,?_⟩,?_⟩
  · intro x y e
    rcases (asGraph_adj G _ _).mp e with ⟨d,rfl|rfl|⟨i,j⟩⟩
    · exact (pos y d.symm).symm
    · exact pos x d
    intro w
    simp only [f,dif_pos i,dif_pos j,Fin.mk.injEq] at w
    exact d (Fin.ext w)
  rintro t ⟨c,p⟩
  let j (i : Fin k) : Fin (m+1) := ⟨i.val,by omega⟩
  have inj : Function.Injective (c ∘ j) := by
    intro i v e
    by_contra d
    have q : j i ≠ j v := fun r => d (Fin.ext (congrArg (@Fin.val (m+1)) r))
    exact p _ _ ((asGraph_adj G _ _).mpr ⟨q,.inr (.inr ⟨i.isLt,v.isLt⟩)⟩) e
  simpa using Fintype.card_le_of_injective _ inj

theorem prescribed_max (m k : ℕ) : (asGraph (cliqueLeaves m k)).maxDegree = m := by
  let H := cliqueLeaves m k
  let G := asGraph H
  have v (x : Fin (m+1)) : G.lastSet x ⊆ univ.erase x := fun y i =>
    mem_erase.mpr ⟨(Loopless.ne (G := G) (asGraph_simple H).1 (mem_filter.mp i).2).symm,mem_univ y⟩
  have bound (x : Fin (m+1)) : #(univ.erase x) = m := by simp
  apply le_antisymm
  · refine sup'_le univ_nonempty G.degree fun x _ => ?_
    rw [← G.lastSet_card (asGraph_simple H)]
    exact (card_le_card (v x)).trans_eq (bound x)
  have w : univ.erase 0 ⊆ G.lastSet 0 := fun _ i =>
    mem_filter.mpr ⟨mem_univ _,(asGraph_adj H _ _).mpr ⟨(mem_erase.mp i).1.symm,.inl rfl⟩⟩
  have u := card_le_card w
  rw [bound,G.lastSet_card (asGraph_simple H)] at u
  exact u.trans (le_sup' _ (mem_univ _))

end Xu.UGraph
