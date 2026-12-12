import XuGraph.Chapter01.TransitiveTournament

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {S : Finset V} {x : V}

def TransitiveOn (S : Finset V) :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, D.Arc u v → D.Arc v w → D.Arc u w

theorem transitive_insert [DecidableEq V] (t : D.Tournament) (h : D.TransitiveOn S)
    (oneSide : (∀ y ∈ S, D.Arc x y) ∨ (∀ y ∈ S, D.Arc y x)) :
    D.TransitiveOn (insert x S) := by
  intro u hu v hv w hw a b
  have no : ¬D.Arc x x := fun l => D.tournament_asymm t l l
  rcases oneSide with out|inc
  · rcases mem_insert.mp hw with rfl|mw
    · rcases mem_insert.mp hv with rfl|mv
      · exact (no b).elim
      · exact (D.tournament_asymm t (out _ mv) b).elim
    rcases mem_insert.mp hu with rfl|mu
    · exact out _ mw
    rcases mem_insert.mp hv with rfl|mv
    · exact (D.tournament_asymm t (out _ mu) a).elim
    exact h u mu v mv w mw a b
  · rcases mem_insert.mp hu with rfl|mu
    · rcases mem_insert.mp hv with rfl|mv
      · exact (no a).elim
      · exact (D.tournament_asymm t (inc _ mv) a).elim
    rcases mem_insert.mp hw with rfl|mw
    · exact inc _ mu
    rcases mem_insert.mp hv with rfl|mv
    · exact (D.tournament_asymm t (inc _ mw) b).elim
    exact h u mu v mv w mw a b

theorem transitive_subset (t : D.Tournament) (n : ℕ) (S : Finset V) (large : 2^n ≤ #S) :
    ∃ T ⊆ S, #T = n+1 ∧ D.TransitiveOn T := by
  classical
  induction n generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := card_pos.mp (by simpa using large)
    refine ⟨{x},singleton_subset_iff.mpr hx,card_singleton _,?_⟩
    intro u hu v hv w hw a _
    simp only [mem_singleton] at hu hv hw
    subst u v w
    exact a
  | succ n ih =>
    obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) large)
    let A := (S.erase x).filter (D.Arc x)
    let B := (S.erase x).filter fun y => ¬ D.Arc x y
    have count : #A + #B = #S - 1 :=
      (card_filter_add_card_filter_not (D.Arc x)).trans (card_erase_of_mem hx)
    rw [pow_succ] at large
    have chooseSide :
        ∃ U ⊆ S.erase x, 2^n ≤ #U ∧ ((∀ y ∈ U, D.Arc x y) ∨ (∀ y ∈ U, D.Arc y x)) := by
      by_cases many : 2^n ≤ #A
      · exact ⟨A,filter_subset _ _,many,.inl (fun y hy => (mem_filter.mp hy).2)⟩
      refine ⟨B,filter_subset _ _,by omega,.inr ?_⟩
      intro y hy
      obtain ⟨m,no⟩ := mem_filter.mp hy
      exact (D.comparable t _ _ (mem_erase.mp m).1.symm).resolve_left no
    obtain ⟨U,sub,lim,side⟩ := chooseSide
    obtain ⟨T,tu,card,ok⟩ := ih U lim
    have inside := tu.trans sub
    refine ⟨insert x T,insert_subset hx (inside.trans (erase_subset _ _)),?_,D.transitive_insert t ok ?_⟩
    · rw [card_insert_of_notMem (fun m => notMem_erase _ _ (inside m)),card]
    exact side.imp (fun a y hy => a y (tu hy)) (fun a y hy => a y (tu hy))

theorem transitive_subtournament [Fintype V] (t : D.Tournament) (n : ℕ)
    (large : 2^n ≤ D.order) : ∃ S : Finset V, #S = n+1 ∧ D.TransitiveOn S := by
  obtain ⟨S,_,p⟩ := D.transitive_subset t n univ (by rw [card_univ];exact large)
  exact ⟨S,p⟩

end Xu.DGraph
