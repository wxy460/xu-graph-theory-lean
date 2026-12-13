import XuGraph.Chapter05.CoverFacts
import XuGraph.Chapter05.MatchingDegree

namespace Xu.UGraph
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} {S T : Set V} {x y : V}

def IndepOn (G : UGraph V E) (S : Set V) := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

theorem Independent.onSet (a : G.Independent S) : G.IndepOn S := a.2.2

theorem IndepOn.mono (a : G.IndepOn T) (s : S ⊆ T) : G.IndepOn S :=
  fun x i y j => a x (s i) y (s j)

theorem Loopless.ne (l : G.Loopless) (a : G.Adj x y) : x ≠ y := (l.adj_iff.mpr a).1

theorem Loopless.single (l : G.Loopless) (x : V) : G.Independent {x} := by
  refine ⟨l,singleton_nonempty x,?_⟩
  rintro _ rfl _ rfl h
  exact l.ne h rfl

theorem IndepOn.insert (a : G.IndepOn S) (l : G.Loopless)
    (h : ∀ y ∈ S, ¬G.Adj x y) : G.Independent (insert x S) := by
  refine ⟨l,insert_nonempty _ _,?_⟩
  rintro _ (rfl|i) _ (rfl|j) b
  · exact l.ne b rfl
  · exact h _ j b
  · exact h _ i (G.adj_symm b)
  exact a _ i _ j b

theorem indep_iff_hits : G.IndepOn S ↔ G.Hits Sᶜ := by
  constructor
  · intro h e
    obtain ⟨⟨u,v⟩,m⟩ := Sym2.mk_surjective (G.ends e)
    change s(u,v) = G.ends e at m
    by_cases i : u ∈ S
    · exact ⟨v,fun j => h u i v j ⟨e,m.symm⟩,by simp [Inc,← m]⟩
    exact ⟨u,i,by simp [Inc,← m]⟩
  rintro h a i b j ⟨e,r⟩
  obtain ⟨z,m,w⟩ := h e
  rw [Inc,r,Sym2.mem_iff] at w
  exact w.elim (fun t => m (t.symm ▸ i)) (fun t => m (t.symm ▸ j))

theorem Hits.indep (a : G.Hits S) : G.IndepOn Sᶜ :=
  indep_iff_hits.mpr (by rwa [compl_compl])

theorem maximal_independent_iff (i : G.Independent S) :
    G.MaximalIndependent S ↔ ∀ x ∉ S, ¬ G.Independent (insert x S) := by
  refine ⟨fun a x m h => m (a.2 h (subset_insert _ _) (mem_insert _ _)),fun h => ⟨i,?_⟩⟩
  intro T a t x w
  by_contra n
  exact h _ n ⟨a.1,insert_nonempty _ _,a.onSet.mono (insert_subset w t)⟩

theorem maximal_iff_minimal [Nonempty E] :
    G.MaximalIndependent S ↔ G.MinimalCover Sᶜ := by
  constructor
  · intro m
    refine ⟨(G.independent_iff_cover m.1.2.1).mp m.1,?_⟩
    intro T a b
    have t : S ⊆ Tᶜ := fun x i z => b z i
    have c : G.Independent Tᶜ := ⟨a.1,m.1.2.1.mono t,(show G.Hits T from a.2.2.2).indep⟩
    exact fun x i => not_not.mp fun j => i (m.2 c t j)
  intro m
  have t : G.IndepOn S := indep_iff_hits.mpr m.1.2.2.2
  have w : S.Nonempty := by
    by_contra! n
    obtain ⟨x⟩ := G.vertices
    have a := m.1.1.single x
    have b := (G.independent_iff_cover a.2.1).mp a
    have u : Sᶜ = univ := by simp [n]
    exact m.2 b (by rw [u];exact subset_univ _) (show x ∈ Sᶜ by simp [u]) rfl
  refine ⟨⟨m.1.1,w,t⟩,?_⟩
  intro T a b x j
  exact not_not.mp fun i => m.2 ((G.independent_iff_cover a.2.1).mp a)
    (compl_subset_compl.mpr b) i j

variable [Finite V]

def independenceNumber (G : UGraph V E) :=
  sSup {n : ℕ | ∃ S, G.Independent S ∧ S.ncard = n}

theorem independent_max (l : G.Loopless) : ∃ S, G.MaximumIndependent S := by
  obtain ⟨x⟩ := G.vertices
  obtain ⟨S,a,k⟩ := (Set.toFinite {S | G.Independent S}).exists_maximalFor Set.ncard _
    ⟨_,l.single x⟩
  exact ⟨S,a,fun _ t => le_of_not_gt fun w => w.not_ge (k t w.le)⟩

theorem MaximumIndependent.number (m : G.MaximumIndependent S) :
    G.independenceNumber = S.ncard := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨_,m.1,rfl⟩,by rintro _ ⟨T,a,rfl⟩;exact m.2 T a⟩

theorem MaximumIndependent.maximal (m : G.MaximumIndependent S) : G.MaximalIndependent S :=
  ⟨m.1,fun _ h t => (eq_of_subset_of_ncard_le t (m.2 _ h)).ge⟩

theorem IndepOn.bound (a : G.IndepOn S) (l : G.Loopless) : S.ncard ≤ G.independenceNumber := by
  obtain ⟨T,m⟩ := independent_max l
  rw [m.number]
  rcases S.eq_empty_or_nonempty with rfl|j
  · simp
  exact m.2 _ ⟨l,j,a⟩

theorem Independent.bound (a : G.Independent S) : S.ncard ≤ G.independenceNumber :=
  a.onSet.bound a.1

theorem independence_pos (l : G.Loopless) : 1 ≤ G.independenceNumber := by
  obtain ⟨x⟩ := G.vertices
  simpa using (l.single x).bound

theorem independence_le (l : G.Loopless) : G.independenceNumber ≤ Nat.card V := by
  obtain ⟨S,m⟩ := independent_max l
  rw [m.number]
  exact ncard_le_card _

theorem MaximumIndependent.complement [Nonempty E] (m : G.MaximumIndependent S) :
    G.MinimumCover Sᶜ := by
  refine ⟨(G.independent_iff_cover m.1.2.1).mp m.1,fun T c => ?_⟩
  have h := (show G.Hits T from c.2.2.2).indep.bound m.1.1
  rw [m.number,ncard_compl] at h
  rw [ncard_compl]
  omega

theorem gallai_vertices (l : G.Loopless) :
    G.independenceNumber + G.coverNumber = Nat.card V := by
  cases isEmpty_or_nonempty E with
  | inl w =>
    have h : G.IndepOn univ := by rintro _ _ _ _ ⟨e,_⟩;exact isEmptyElim e
    rw [G.empty_numbers.2,add_zero]
    exact (independence_le l).antisymm ((ncard_univ _).symm.trans_le (h.bound l))
  | inr w =>
    obtain ⟨S,m⟩ := independent_max l
    rw [m.number,m.complement.number,ncard_compl]
    exact Nat.add_sub_of_le (ncard_le_card _)

end
end Xu.UGraph
