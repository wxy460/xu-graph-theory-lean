import XuGraph.Chapter05.Independent
import XuGraph.Chapter05.CoverValues
import XuGraph.Chapter05.CycleCover
import XuGraph.Chapter01.LineObstructions

namespace Xu
open Set
noncomputable section
variable {V E : Type*}

namespace DGraph
variable (D : DGraph V E) {S : Set V}

def Independent (S : Set V) :=
  (∀ e, ¬ D.Loop e) ∧ S.Nonempty ∧ ∀ x ∈ S, ∀ y ∈ S, ¬D.Arc x y

theorem independent_iff : D.Independent S ↔ D.underlying.Independent S := by
  have h : D.underlying.Loopless ↔ ∀ e, ¬ D.Loop e := by
    simp [UGraph.Loopless,UGraph.Loop,underlying,Loop]
  rw [Independent,UGraph.Independent,h]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro m x a y b t
    exact ((D.underlying_adj _ _).mp t).elim (m x a y b) (m y b x a)
  exact fun m x a y b t => m x a y b ((D.underlying_adj _ _).mpr (.inl t))

end DGraph

namespace UGraph
variable {G : UGraph V E} {S : Set V} {n : ℕ}

theorem Independent.reduced (a : G.Independent S) :
    letI := G.vertices
    (asGraph G.reduced).Independent S := by
  letI := G.vertices
  exact ⟨(asGraph_simple _).1,a.2.1,fun x i y j h => a.onSet _ i _ j
    ((asGraph_adj _ _ _).mp h).2⟩

theorem line_independent [Nonempty E] (l : G.Loopless) {M : Set E} :
    G.Matching M ↔ (asGraph G.line).Independent M := by
  simp only [Matching,Independent,asGraph_adj,line,l,true_and]
  refine ⟨fun h => ⟨(asGraph_simple _).1,h.1,?_⟩,fun h => ⟨h.2.1,?_⟩⟩
  · exact fun _ i _ j u => h.2 _ i _ j u.1 u
  exact fun _ i _ j _ => h.2.2 _ i _ j

theorem line_number [Finite E] [Nonempty E] (l : G.Loopless) :
    G.matchNumber = (asGraph G.line).independenceNumber := by
  unfold matchNumber independenceNumber
  simp_rw [line_independent l]

theorem reduced_independence [Nonempty V] (l : G.Loopless) :
    (asGraph G.reduced).independenceNumber = G.independenceNumber := by
  have j : (asGraph G.reduced).Loopless := (asGraph_simple _).1
  simp only [independenceNumber,Independent,asGraph_adj,l.adj_iff,j,l]

variable [Finite V]

theorem maximum_iff_minimum [Nonempty E] :
    G.MaximumIndependent S ↔ G.MinimumCover Sᶜ := by
  refine ⟨MaximumIndependent.complement,fun h => ?_⟩
  have a := (maximal_iff_minimal.mpr h.minimal).1
  refine ⟨a,fun T t => ?_⟩
  have u := h.2 _ ((G.independent_iff_cover t.2.1).mp t)
  rw [ncard_compl,ncard_compl] at u
  have w := ncard_le_card T
  omega

theorem alpha_one (g : G.Simple) : G.independenceNumber = 1 ↔ G.Complete := by
  constructor
  · intro a
    refine ⟨g,fun x y d => ?_⟩
    by_contra n
    have t := ((Loopless.single g.1 y).onSet.insert g.1 (x := x) (by simpa using n)).bound
    rw [a,ncard_insert_of_notMem (by simpa using d),ncard_singleton] at t
    omega
  intro c
  obtain ⟨S,m⟩ := independent_max g.1
  apply le_antisymm _ (independence_pos g.1)
  rw [m.number]
  exact (ncard_le_one (Set.toFinite _)).mpr fun x i y j =>
    by_contra fun n => m.1.onSet _ i _ j (c.2 _ _ n)

theorem alpha_order (l : G.Loopless) :
    G.independenceNumber = Nat.card V ↔ G.Edgeless := by
  constructor
  · intro a
    obtain ⟨S,m⟩ := independent_max l
    have u : S = univ := eq_of_subset_of_ncard_le (subset_univ _) (by rw [ncard_univ,← a,m.number])
    subst S
    refine ⟨fun e => ?_⟩
    exact m.1.onSet _ trivial _ trivial ⟨e,(G.ends e).out_eq.symm⟩
  intro a
  haveI : IsEmpty E := a
  simpa [G.empty_numbers.2] using gallai_vertices l

theorem cycle_independence (p : 0 < n) : (cycleGraph n).independenceNumber = (n+1)/2 := by
  have h := gallai_vertices (rim_loopless p)
  rw [(cycle_values p).2,Nat.card_fin] at h
  omega

theorem Sides.biclique_independence [Finite E] (B : G.Sides)
    (a : ∀ x ∈ B.X, ∀ y ∈ B.Y, G.Adj x y) :
    G.independenceNumber = max B.X.ncard B.Y.ncard := by
  have t := gallai_vertices B.no_loops
  rw [(B.biclique_values a).2] at t
  have w := ncard_union_eq B.apart
  rw [show B.X ∪ B.Y = univ from eq_univ_of_forall B.total,ncard_univ] at w
  omega

end UGraph
end
end Xu
