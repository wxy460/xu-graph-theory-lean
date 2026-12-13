import XuGraph.Chapter04.ShortRoutes

namespace Xu
open Finset

namespace DGraph
variable {V E : Type*} (D : DGraph V E) {x y u : V} {k : ℕ} {e : E}

theorem first_or_long (d : x ≠ y) (a : D.ends e = (x,u)) (p : D.DirectedWalk x y) :
    D.distance u y + 1 ≤ (p.length : ℕ∞) ∨ ∃ g ∈ p.edges, D.tail g = x ∧ g ≠ e := by
  cases p with
  | nil => contradiction
  | @cons _ b _ g t q =>
    rcases eq_or_ne g e with rfl|w
    · obtain rfl : b = u := congrArg Prod.snd (t.symm.trans a)
      left
      change D.distance _ _ + 1 ≤ ((q.length + 1 : ℕ) : ℕ∞)
      rw [Nat.cast_succ]
      exact add_le_add_left q.distance_le _
    exact .inr ⟨_,List.mem_cons_self,congrArg Prod.fst t,w⟩

variable [Fintype E] [DecidableEq V]

theorem many_force_long (d : x ≠ y) (a : D.ends e = (x,u)) (L : List (D.DirectedWalk x y))
    (n : (L.flatMap Chain.edges).Nodup) (m : D.outDegree x ≤ L.length) :
    ∃ p ∈ L, D.distance u y + 1 ≤ (p.length : ℕ∞) := by
  classical
  by_contra! no
  let F := univ.filter (fun g => D.tail g = x)
  have h := packing_bound Chain.edges L (F.erase e) n (by
    intro p i
    obtain ⟨g,j,r,w⟩ := (D.first_or_long d a p).resolve_left (no p i).not_ge
    exact ⟨g,j,mem_erase.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,r⟩⟩⟩)
  have t : e ∈ F := mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst a⟩
  have b : D.outDegree x = F.card := by rw [outDegree,← card_filter]
  exact (card_erase_lt_of_mem t).not_ge (b.ge.trans (m.trans h))

variable [Fintype V]

omit [Fintype E] in
theorem outside_predecessor (n : 3 ≤ D.order) (b : 2 ≤ k)
    (r : ∀ x y, x ≠ y → Chain.InnerPaths D.step x y k) (u y : V) :
    ∃ x, x ≠ y ∧ x ≠ u ∧ D.Arc x u := by
  obtain ⟨z,_,m⟩ := exists_mem_notMem_of_card_lt_card
    (show ({u,y} : Finset V).card < (univ : Finset V).card from
      lt_of_le_of_lt card_le_two (by rw [card_univ]; exact n))
  simp only [mem_insert,mem_singleton,not_or] at m
  have i := r z u m.1
  by_contra! w
  let S := ({u,y} : Set V)ᶜ
  have j : z ∈ S := by simp [S,m.1,m.2]
  have a : u ∉ S := by simp [S]
  have p (q : D.DirectedWalk z u) : y ∈ q.vertices := by
    obtain ⟨e,t,v,l,g,o,s⟩ := q.leave j a
    simp [S] at l
    simp only [S,Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,not_not] at o
    rcases o with rfl|rfl
    · exact (w v l.2 l.1 ⟨e,s⟩).elim
    exact q.vertex_of_edge D.compatible t (by rw [D.compatible s];simp)
  by_cases eq : y = u
  · subst y
    obtain ⟨L,t,_,_,_⟩ := i
    have l : L ≠ [] := by rintro rfl; simp at t; omega
    obtain ⟨q,_⟩ := List.exists_mem_of_ne_nil L l
    obtain ⟨e,_,v,g,f,h,s⟩ := q.leave j a
    simp [S] at g h
    exact w v g g ⟨e,by rw [s,h]⟩
  have t := i.bound (S := {y}) ⟨by simp [m.2],by simp [Ne.symm eq],
    fun q => ⟨y,p q,mem_singleton_self y⟩⟩
  rw [card_singleton] at t
  omega

def HasInnerFamily (k : ℕ) :=
  ∀ x y, x ≠ y → ∃ L : List (D.DirectedWalk x y), L.length = k ∧ Chain.InnerFamily L

def LongFamily (k : ℕ) := ∃ x y, x ≠ y ∧
  ∀ L : List (D.DirectedWalk x y), L.length = k → Chain.InnerFamily L →
    ∃ p ∈ L, D.diameter + 1 ≤ (p.length : ℕ∞)

theorem wide_diameter (n : 3 ≤ D.order) (b : 2 ≤ k) (h : D.Regular k)
    (r : D.HasInnerFamily k) : D.LongFamily k := by
  obtain ⟨u,y,t⟩ := Chain.diametral D.step D.vertices
  obtain ⟨x,d,_,e,a⟩ := D.outside_predecessor n b (by
    intro v w i
    obtain ⟨L,z,l⟩ := r v w i
    exact ⟨L,z,l.nodup,l.apart,fun p m => p.simple_path D.compatible (l.simple p m)⟩) u y
  refine ⟨x,y,d,fun L m g => ?_⟩
  change D.distance u y = D.diameter at t
  rw [← t]
  exact D.many_force_long d a L (D.family_edges g) ((h x).1.trans m.symm).le

end DGraph

namespace ParallelPair

def D : DGraph Bool (Bool × Bool) := ⟨inferInstance,fun e => (e.1,!e.1)⟩
def two (x : Bool) : List (D.DirectedWalk x (!x)) :=
  [.cons (x,false) rfl (.nil _),.cons (x,true) rfl (.nil _)]

theorem family : D.HasInnerFamily 2 := by
  intro x y d
  obtain rfl : (!x) = y := by cases x <;> cases y <;> simp_all
  refine ⟨two x,rfl,?_,?_,?_⟩
  · simp [two]
  · simp [two,Chain.InternallyDisjoint,Chain.vertices]
  simp [two,Chain.Simple,Chain.vertices]

theorem counter : D.Regular 2 ∧ (∀ e, ¬D.Loop e) ∧ D.diameter = 1 ∧
    D.HasInnerFamily 2 ∧ ¬ D.LongFamily 2 := by
  have t : D.diameter = 1 := D.diameter_one.mpr (by unfold DGraph.Arc;decide)
  refine ⟨by unfold DGraph.Regular;decide,by unfold DGraph.Loop;decide,t,family,?_⟩
  rintro ⟨x,y,d,h⟩
  obtain ⟨L,m,g⟩ := family x y d
  obtain ⟨p,i,w⟩ := h L m g
  have r := List.Nodup.length_le_card (g.simple p i)
  rw [Chain.length_vertices,Fintype.card_bool] at r
  rw [t] at w
  have a : 2 ≤ p.length := ENat.coe_le_coe.mp (by rw [Nat.cast_ofNat]; exact w)
  omega

theorem short_choices (x y : Bool) (d : x ≠ y) :
    ∃ L : List (D.DirectedWalk x y), L.length = 2 ∧ L.Nodup ∧
      L.Pairwise Chain.InternallyDisjoint ∧ (∀ p ∈ L, p.Path) ∧
      ∀ p ∈ L, (p.length : ℕ∞) < D.diameter + 1 := by
  obtain ⟨L,m,g⟩ := family x y d
  refine ⟨L,m,g.nodup,g.apart,fun p i => p.simple_path D.compatible (g.simple p i),fun p i => ?_⟩
  have r := List.Nodup.length_le_card (g.simple p i)
  rw [Chain.length_vertices,Fintype.card_bool] at r
  rw [counter.2.2.1]
  exact lt_of_le_of_lt (show (p.length : ℕ∞) ≤ 1 by
    rw [← Nat.cast_one (R := ℕ∞)]; exact ENat.coe_le_coe.mpr (by omega))
    (by norm_num)

def across : D.DirectedWalk false true :=
  .cons (false,false) (y := true) rfl (.cons (true,false) (y := false) rfl
    (.cons (false,true) rfl (.nil _)))

theorem return_inside : across.Path ∧ ¬across.Simple ∧ across.length = 3 ∧
    across.InternallyDisjoint (.cons (false,false) rfl (.nil true)) := by
  refine ⟨by unfold Chain.Path Chain.Trail;decide,by unfold Chain.Simple;decide,rfl,?_⟩
  intro v _ _
  cases v <;> simp

end ParallelPair
end Xu
