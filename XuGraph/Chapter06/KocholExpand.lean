import XuGraph.Chapter06.KocholBase

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
noncomputable section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}

abbrev LPort (E : Type) := (E × Bool) ⊕ Fin 5
abbrev Box (E : Type) := LPort E ⊕ Fin 5
abbrev BigEdge (V E : Type) := E ⊕ (V × LPort E × Fin 5)

def expansion (D : DGraph V E) : DGraph (V × Box E) (BigEdge V E) where
  vertices := D.vertices.elim fun x => ⟨(x,.inr 0)⟩
  ends
    | .inl i => ((D.tail i,.inl (.inl (i,false))), (D.head i,.inl (.inl (i,true))))
    | .inr (v,a,b) => ((v,.inl a),(v,.inr b))

theorem simple (D : DGraph V E) : (expansion D).underlying.Simple := by
  constructor
  · rintro (i|⟨v,a,b⟩) <;>
      simp [UGraph.Loop,DGraph.underlying,DGraph.tail,DGraph.head,expansion]
  rintro (i|⟨v,a,b⟩) (j|⟨w,c,d⟩) <;>
    simp [DGraph.underlying,DGraph.tail,DGraph.head,expansion]
  grind

theorem recover [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (h : Realized (expansion D)) : Realized D := by
  obtain ⟨f,b,n⟩ := h
  refine ⟨fun i => f (.inl i),funext fun v => ?_,fun i => n _⟩
  have e := transport Prod.fst b v
  rw [Fintype.sum_sum_type] at e
  simpa [expansion,DGraph.tail,DGraph.head,bd] using e

theorem distinct_five [Fintype E] (D : DGraph V E) (U : Set V) (f : Fin 5 → E)
    (i : Function.Injective f) (c : ∀ j, ¬(D.tail (f j) ∈ U ↔ D.head (f j) ∈ U)) :
    5 ≤ #(D.underlying.cutFin U) := by
  rw [show 5 = #(univ : Finset (Fin 5)) by simp]
  apply card_le_card_of_injOn f
  · intro j _
    rw [mem_coe,D.underlying.mem_cutFin,D.underlying.sides (x := D.tail (f j)) (y := D.head (f j)) rfl]
    exact c j
  exact i.injOn

theorem fiber_split [Fintype V] [Fintype E] (D : DGraph V E) (U : Set (V × Box E))
    (x : V) (b : ¬∀ i : Box E, (x,i) ∈ U ↔ (x,(.inr 0 : Box E)) ∈ U) :
    5 ≤ #((expansion D).underlying.cutFin U) := by
  by_cases j : ∀ i : Fin 5, (x,(.inr i : Box E)) ∈ U ↔ (x,(.inr 0 : Box E)) ∈ U
  · obtain ⟨a,w⟩ : ∃ a : LPort E, ¬ ((x,(.inl a : Box E)) ∈ U ↔ (x,(.inr 0 : Box E)) ∈ U) := by
      by_contra! h
      exact b (by rintro (i|i); exact h i; exact j i)
    apply distinct_five _ _ (fun i => Sum.inr (x,a,i))
    · intro i k e
      simpa using e
    exact fun i t => w (t.trans (j i))
  obtain ⟨a,w⟩ := not_forall.mp j
  let f (i : Fin 5) : BigEdge V E :=
    Sum.inr (x,.inr i,if (x,(.inl (.inr i) : Box E)) ∈ U ↔ (x,(.inr 0 : Box E)) ∈ U then a else 0)
  apply distinct_five _ _ f
  · intro i k e
    exact (show i=k ∧ _ from by simpa [f] using e).1
  intro i
  unfold f
  split
  next p => exact fun t => w (t.symm.trans p)
  next p => exact p

theorem expansion_five [Fintype V] [Fintype E] (h : D.underlying.KEdgeConnected 5) :
    (expansion D).underlying.KEdgeConnected 5 := by
  letI : Nonempty V := D.vertices
  haveI : Nontrivial V := by
    by_contra! z
    have a := D.underlying.symmetric.edge_subsingleton
    rw [D.underlying.symmetric_edge] at a
    unfold UGraph.KEdgeConnected at h
    omega
  rw [UGraph.k_edge_iff]
  intro U a b
  by_cases s : ∀ x : V, ∀ i : Box E, (x,i) ∈ U ↔ (x,(.inr 0 : Box E)) ∈ U
  · let T : Set V := {x | (x,(.inr 0 : Box E)) ∈ U}
    obtain ⟨⟨x,i⟩,m⟩ := a
    obtain ⟨⟨y,j⟩,n⟩ := b
    apply le_trans (D.underlying.k_edge_iff.mp h T ⟨x,(s x i).mp m⟩ ⟨y,mt (s y j).mpr n⟩)
    apply card_le_card_of_injOn (Sum.inl : E → BigEdge V E)
    · intro e k
      rw [mem_coe,D.underlying.mem_cutFin,D.underlying.sides (x := D.tail e) (y := D.head e) rfl] at k
      rw [mem_coe,UGraph.mem_cutFin,(expansion D).underlying.sides
        (x := (D.tail e,.inl (.inl (e,false)))) (y := (D.head e,.inl (.inl (e,true)))) rfl,
          s (D.tail e) (.inl _),s (D.head e) (.inl _)]
      exact k
    exact Sum.inl_injective.injOn
  obtain ⟨x,i⟩ := not_forall.mp s
  exact fiber_split D U x i

theorem Claim.all_graphs (h : Claim 5) : Full 5 := by
  intro V E _ _ _ D a
  classical
  exact recover (of_flow (h _ (simple D) (expansion_five a)))

end Kochol

end
end Xu
