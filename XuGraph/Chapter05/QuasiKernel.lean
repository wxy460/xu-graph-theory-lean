import XuGraph.Chapter05.IndependentValues
import XuGraph.Chapter01.Kings

namespace Xu.DGraph
open Set
variable {V E : Type*} {D : DGraph V E} {S T : Set V} {x y : V}

def TwoOn (D : DGraph V E) (T : Set V) (x y : V) :=
  x = y ∨ D.Arc x y ∨ ∃ z ∈ T, D.Arc x z ∧ D.Arc z y

def QuasiSource (D : DGraph V E) (S : Set V) :=
  D.Independent S ∧ ∀ y ∉ S, ∃ x ∈ S, D.distance x y ≤ 2

theorem TwoOn.mono (r : D.TwoOn S x y) (j : S ⊆ T) : D.TwoOn T x y := by
  rcases r with t|t|⟨z,m,u,v⟩
  · exact .inl t
  · exact .inr (.inl t)
  exact .inr (.inr ⟨z,j m,u,v⟩)

theorem TwoOn.bound (r : D.TwoOn T x y) : D.distance x y ≤ 2 := by
  refine Chain.distance_two.mpr ?_
  rcases r with t|t|⟨z,_,u,v⟩
  · exact .inl t
  · exact .inr (.inl t)
  exact .inr (.inr ⟨z,u,v⟩)

theorem quasi_on (l : ∀ e, ¬D.Loop e) (u : T.Finite) :
    ∃ S ⊆ T, (∀ x ∈ S, ∀ y ∈ S, ¬D.Arc x y) ∧ ∀ y ∈ T, ∃ x ∈ S, D.TwoOn T x y := by
  generalize h : T.ncard = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨v,m⟩
    · exact ⟨∅,Subset.rfl,fun _ i => i.elim,fun _ i => i.elim⟩
    let A := {x ∈ T | x ≠ v ∧ ¬D.Arc v x}
    have sub : A ⊆ T := fun _ a => a.1
    have w : A.ncard < n := h ▸ ncard_lt_ncard (show A ⊂ T from
      ⟨sub,fun t => (t m).2.1 rfl⟩) u
    obtain ⟨B,b,a,r⟩ := ih _ w (u.subset sub) rfl
    by_cases k : ∃ x ∈ B, D.Arc x v
    · obtain ⟨z,g,t⟩ := k
      refine ⟨B,b.trans sub,a,fun y i => ?_⟩
      by_cases p : y = v
      · exact ⟨z,g,.inr (.inl (p.symm ▸ t))⟩
      by_cases q : D.Arc v y
      · exact ⟨z,g,.inr (.inr ⟨v,m,t,q⟩)⟩
      obtain ⟨x,j,d⟩ := r y ⟨i,p,q⟩
      exact ⟨x,j,d.mono sub⟩
    push Not at k
    refine ⟨insert v B,insert_subset m (b.trans sub),?_,fun y i => ?_⟩
    · rintro _ (rfl|i) _ (rfl|j)
      · rintro ⟨e,t⟩
        exact l e (by rw [Loop,tail,head,t])
      · exact (b j).2.2
      · exact k _ i
      exact a _ i _ j
    by_cases p : y = v
    · exact ⟨v,mem_insert _ _,.inl p.symm⟩
    by_cases q : D.Arc v y
    · exact ⟨v,mem_insert _ _,.inr (.inl q)⟩
    obtain ⟨z,j,d⟩ := r y ⟨i,p,q⟩
    exact ⟨z,mem_insert_of_mem _ j,d.mono sub⟩

theorem chvatal_lovasz [Finite V] (l : ∀ e, ¬D.Loop e) : ∃ S, D.QuasiSource S := by
  obtain ⟨S,_,i,j⟩ := quasi_on l (Set.toFinite univ)
  obtain ⟨v⟩ := D.vertices
  obtain ⟨w,a,_⟩ := j v trivial
  exact ⟨S,⟨l,⟨w,a⟩,i⟩,fun y _ => (j y trivial).imp (fun _ t => ⟨t.1,t.2.bound⟩)⟩

def twoArcs : DGraph (Fin 4) Bool :=
  ⟨inferInstance,fun b => if b then (2,3) else (0,1)⟩

theorem not_one_source : (∀ e, ¬twoArcs.Loop e) ∧
    ¬ ∃ S, twoArcs.Independent S ∧ ∃ x ∈ S, ∀ y ∉ S, twoArcs.distance x y ≤ 2 := by
  refine ⟨by unfold Loop;decide,?_⟩
  have k : ∀ x, ∃ y z, twoArcs.Arc y z ∧ ¬twoArcs.distance x y ≤ 2 ∧
      ¬twoArcs.distance x z ≤ 2 := by
    simp only [distance,Chain.distance_two,Arc]
    decide +kernel
  rintro ⟨S,i,x,_,t⟩
  obtain ⟨y,z,a,b,c⟩ := k x
  exact i.2.2 y (by_contra fun n => b (t y n)) z (by_contra fun n => c (t z n)) a

end Xu.DGraph
