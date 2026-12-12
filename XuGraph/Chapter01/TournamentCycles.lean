import XuGraph.Chapter01.TournamentDeletion

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {S : Set V} (h : S.Nonempty)

def PredecessorClosed (S : Set V) := ∀ ⦃x y⦄, D.Arc x y → y ∈ S → x ∈ S

theorem reaches_closed (cl : D.PredecessorClosed S) (x y : V) (r : D.Reaches x y)
    (hx : x ∈ S) (hy : y ∈ S) : (D.induce h).Reaches ⟨x,hx⟩ ⟨y,hy⟩ := by
  induction r with
  | refl => exact .refl
  | @tail a b _ e ih =>
    have ha := cl e hy
    exact Relation.ReflTransGen.tail (ih ha) ((D.induce_arc h ⟨a,ha⟩ ⟨b,hy⟩).mpr e)

theorem reverse_tournament (t : D.Tournament) : D.reverse.Tournament := by
  have eq : D.reverse.underlying = D.underlying := by
    unfold underlying
    congr 1
    exact funext fun _ => Sym2.eq_swap
  unfold Tournament
  rw [eq]
  exact t

variable [Fintype V]

theorem source_component : ∃ S : Set V, ∃ h : S.Nonempty, D.PredecessorClosed S ∧
    (D.induce h).Strong := by
  classical
  haveI := D.vertices
  obtain ⟨u,_,small⟩ := exists_min_image univ (fun x => #(D.ancestors x)) univ_nonempty
  let A := {x | D.Reaches x u}
  have ne : A.Nonempty := ⟨u,.refl⟩
  have cl : D.PredecessorClosed A := fun _ _ a m => Relation.ReflTransGen.head a m
  refine ⟨A,ne,cl,?_⟩
  intro x y
  have uy : D.Reaches u y := by
    by_contra bad
    exact (D.ancestor_lt y.property bad).not_ge (small y (mem_univ _))
  exact D.reaches_closed ne cl x y (Relation.ReflTransGen.trans x.property uy) x.property y.property

variable [Fintype E] [DecidableEq V]

omit [Fintype V] in
theorem induce_inDegree [Fintype (Subgraph.induced D.Inc S h).edges]
    (cl : D.PredecessorClosed S) (x : S) : (D.induce h).inDegree x = D.inDegree x := by
  unfold inDegree
  rw [← card_filter,← card_filter]
  apply card_bij (fun e _ => e.val)
  · exact fun _ m => mem_filter.mpr ⟨mem_univ _,congrArg Subtype.val (mem_filter.mp m).2⟩
  · exact fun _ _ _ _ k => Subtype.ext k
  intro e m
  have he := (mem_filter.mp m).2
  have a : D.head e ∈ S := he.symm ▸ x.property
  have b : D.tail e ∈ S := cl ⟨e,rfl⟩ a
  have mem : ∀ z, D.Inc e z → z ∈ S := by
    rintro z (r|r)
    · exact r ▸ b
    exact r ▸ a
  exact ⟨⟨e,mem⟩,mem_filter.mpr ⟨mem_univ _,Subtype.ext he⟩,rfl⟩

theorem tournament_in_bound (t : D.Tournament) {k : ℕ} (lo : ∀ x, k ≤ D.inDegree x) :
    2 * k + 1 ≤ D.order := by
  have le : D.order * k ≤ D.size := by
    rw [← D.degree_sums.2]
    simpa [order] using card_nsmul_le_sum univ D.inDegree k (fun x _ => lo x)
  have pos : 0 < D.order := Fintype.card_pos_iff.mpr D.vertices
  have b : D.order * (2*k) ≤ D.order * (D.order - 1) := by
    rw [← D.tournament_size t,mul_left_comm]
    exact Nat.mul_le_mul_left 2 le
  have := Nat.le_of_mul_le_mul_left b pos
  omega

theorem tournament_minIn_cycle (t : D.Tournament) (pos : 0 < D.minIn) :
    Chain.CycleLength D.step (2 * D.minIn + 1) := by
  classical
  obtain ⟨S,hS,cl,s⟩ := D.source_component
  let A := D.induce hS
  have atour := D.induce_tournament hS t
  have lower : ∀ x : S, D.minIn ≤ A.inDegree x := by
    intro x
    rw [show A.inDegree x = D.inDegree x from D.induce_inDegree hS cl x]
    exact inf'_le D.inDegree (mem_univ _)
  have b := A.tournament_in_bound atour lower
  obtain ⟨x⟩ := A.vertices
  exact D.induce_cycle hS ⟨x,A.moon atour s x _ (by omega) b⟩

theorem tournament_long_cycle (t : D.Tournament) (pos : 0 < max D.minOut D.minIn) :
    Chain.CycleLength D.step (2 * max D.minOut D.minIn + 1) := by
  rcases le_total D.minOut D.minIn with le|le
  · rw [max_eq_right le] at pos ⊢
    exact D.tournament_minIn_cycle t pos
  rw [max_eq_left le] at pos ⊢
  exact D.reverse_cycle.mp (D.reverse.tournament_minIn_cycle (D.reverse_tournament t) pos)

end Xu.DGraph
