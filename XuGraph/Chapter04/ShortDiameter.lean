import XuGraph.Chapter04.Whitney
import XuGraph.Chapter01.Kings
import XuGraph.Chapter01.Converse
import XuGraph.Chapter01.ComponentCounts

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*} {x y : V} {S : Set V}

namespace DGraph
variable (D : DGraph V E)

theorem reverse_arc : D.reverse.Arc x y ↔ D.Arc y x :=
  exists_congr fun _ => D.reverse_step

theorem arc_distinct (s : D.Simple) (m : D.Arc x y) : x ≠ y := by
  obtain ⟨e,b⟩ := m
  rintro rfl
  exact s.1 e ((congrArg Prod.fst b).trans (congrArg Prod.snd b).symm)

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem exits_bound (s : D.Simple) (i : x ∈ S)
    (a : ∀ u ∈ S, ∃ v ∉ S, D.Arc u v) : D.outDegree x ≤ D.outSize S := by
  rw [D.out_card s,outSize,← card_filter]
  let f : E → V := fun e => if D.tail e = x then D.head e else D.tail e
  refine (card_le_card (t := (univ.filter (D.Leaves S)).image f) ?_).trans card_image_le
  intro z b
  have m := (mem_filter.mp b).2
  by_cases u : z ∈ S
  · obtain ⟨v,j,e,w⟩ := a z u
    have d := D.arc_distinct s m
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simp [Leaves,tail,head,w,u,j]⟩,
      by simp [f,tail,w,d.symm]⟩
  obtain ⟨e,w⟩ := m
  exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simp [Leaves,tail,head,w,i,u]⟩,
    by simp [f,tail,head,w]⟩

theorem short_cut (s : D.Simple) (hd : D.diameter ≤ 2)
    (a : S.Nonempty) (b : Sᶜ.Nonempty) : D.minDegree ≤ D.outSize S := by
  by_cases w : ∀ u ∈ S, ∃ v ∉ S, D.Arc u v
  · obtain ⟨u,i⟩ := a
    exact le_trans (min_le_left _ _) ((inf'_le D.outDegree (mem_univ u)).trans (D.exits_bound s i w))
  push Not at w
  obtain ⟨u,i,m⟩ := w
  obtain ⟨y,j⟩ := b
  have t : ∀ v ∈ Sᶜ, ∃ z ∉ Sᶜ, D.reverse.Arc v z := by
    intro v h
    have ne : u ≠ v := by rintro rfl; exact h i
    rcases Chain.distance_two.mp (Chain.diameter_le.mp hd u v) with e|p|⟨z,p,q⟩
    · exact (ne e).elim
    · exact (m v h p).elim
    exact ⟨z,fun o => m z o p,D.reverse_arc.mpr q⟩
  have c := D.reverse.exits_bound (D.reverse_simple s) j t
  rw [D.reverse_out,D.complement_in,(D.reverse_degrees y).1] at c
  exact le_trans (min_le_right _ _) ((inf'_le D.inDegree (mem_univ y)).trans c)

theorem jolivet (s : D.Simple) (hd : D.diameter ≤ 2) :
    D.edgeConnectivity = D.minDegree := by
  refine le_antisymm D.edge_minDegree ?_
  cases subsingleton_or_nontrivial V with
  | inl h =>
    obtain ⟨x⟩ := D.vertices
    have e : D.outDegree x = 0 := by
      rw [D.out_card s,card_eq_zero,filter_eq_empty_iff]
      exact fun y _ m => D.arc_distinct s m (h.allEq _ _)
    exact le_trans (min_le_left _ _) ((inf'_le D.outDegree (mem_univ x)).trans (by rw [e];simp))
  | inr h =>
    exact D.k_edge_iff.mpr (fun _ a b => D.short_cut s hd a b)

theorem indegree_count (s : D.Simple) (y : V) :
    D.inDegree y = #{z | D.Arc z y} := by
  rw [← (D.reverse_degrees y).1,D.reverse.out_card (D.reverse_simple s)]
  exact congrArg card (filter_congr fun _ _ => D.reverse_arc)

theorem two_by_degree (s : D.Simple) (d : x ≠ y) (m : ¬D.Arc x y)
    (b : D.order - 1 ≤ D.outDegree x + D.inDegree y) :
    ∃ z, D.Arc x z ∧ D.Arc z y := by
  by_contra! h
  let A := univ.filter (D.Arc x)
  let B := univ.filter fun z => D.Arc z y
  have a : Disjoint A B := disjoint_left.mpr fun z i j =>
    h z (mem_filter.mp i).2 (mem_filter.mp j).2
  have u : x ∉ A ∪ B := by
    simp [A,B,m,show ¬ D.Arc x x from fun p => D.arc_distinct s p rfl]
  have v : y ∉ A ∪ B := by
    simp [A,B,m,show ¬ D.Arc y y from fun p => D.arc_distinct s p rfl]
  have r := card_le_univ (insert x (insert y (A ∪ B)))
  rw [card_insert_of_notMem (by simp [d,u]),card_insert_of_notMem v,card_union_of_disjoint a] at r
  rw [order,D.out_card s,D.indegree_count s] at b
  change Fintype.card V - 1 ≤ A.card + B.card at b
  omega

theorem diameter_two_sum (s : D.Simple)
    (q : ∀ x y, x ≠ y → ¬D.Arc x y → D.order - 1 ≤ D.outDegree x + D.inDegree y) :
    D.diameter ≤ 2 := by
  apply Chain.diameter_le.mpr
  intro x y
  apply Chain.distance_two.mpr
  by_cases d : x = y
  · exact Or.inl d
  by_cases m : D.Arc x y
  · exact Or.inr (Or.inl m)
  exact Or.inr (Or.inr (D.two_by_degree s d m (q x y d m)))

end DGraph

namespace UGraph
variable (G : UGraph V E)

theorem paired_short : G.symmetric.diameter ≤ 2 ↔ G.diameter ≤ 2 := by
  rw [DGraph.diameter,diameter,Chain.diameter_le,Chain.diameter_le]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  rw [Chain.distance_two,Chain.distance_two]
  change x = y ∨ G.symmetric.Arc x y ∨ (∃ z, G.symmetric.Arc x z ∧ G.symmetric.Arc z y) ↔
    x = y ∨ G.Adj x y ∨ (∃ z, G.Adj x z ∧ G.Adj z y)
  simp_rw [G.paired_arc]

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem plesnik (s : G.Simple) (hd : G.diameter ≤ 2) : G.edgeConnectivity = G.minDegree := by
  rw [← G.symmetric_edge,← G.symmetric_min]
  exact G.symmetric.jolivet (G.symmetric_simple s) (G.paired_short.mpr hd)

theorem diameter_two_sum (s : G.Simple)
    (q : ∀ x y, x ≠ y → ¬G.Adj x y → G.order - 1 ≤ G.degree x + G.degree y) :
    G.diameter ≤ 2 := by
  apply G.paired_short.mp
  apply G.symmetric.diameter_two_sum (G.symmetric_simple s)
  intro x y i m
  rw [(G.symmetric_degrees x).1,(G.symmetric_degrees y).2]
  exact q _ _ i (G.paired_arc.not.mp m)

theorem edge_degree_sum (s : G.Simple) (q : ∀ x y, x ≠ y → G.order < G.degree x + G.degree y) :
    G.edgeConnectivity = G.minDegree :=
  G.plesnik s (G.diameter_two_sum s (fun x y d _ => (Nat.sub_le _ _).trans (q x y d).le))

theorem edge_half_order (s : G.Simple) (q : G.order / 2 ≤ G.minDegree) :
    G.edgeConnectivity = G.minDegree := by
  apply G.plesnik s
  apply G.diameter_two_sum s
  intro x y _ _
  have a := q.trans (inf'_le G.degree (mem_univ x))
  have b := q.trans (inf'_le G.degree (mem_univ y))
  omega

end UGraph
end Xu
