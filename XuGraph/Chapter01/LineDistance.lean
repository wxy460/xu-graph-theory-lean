import XuGraph.Chapter01.Distance
import XuGraph.Chapter01.Isomorphisms

namespace Xu
variable {V E W F : Type*} {x y : V} {R : E → V → V → Prop} {S : F → W → W → Prop}

theorem Chain.drop_last (p : Chain R x y) (h : p.length ≠ 0) :
    ∃ z e, R e z y ∧ ∃ q : Chain R x z, p.length = q.length + 1 := by
  induction p with
  | nil => exact (h rfl).elim
  | @cons a b c e step r ih =>
    by_cases zero : r.length = 0
    · have ebc := r.zero_endpoints zero
      subst c
      exact ⟨a,e,step,.nil _,congrArg Nat.succ zero⟩
    obtain ⟨z,t,u,q,eq⟩ := ih zero
    exact ⟨z,t,u,.cons e step q,congrArg Nat.succ eq⟩

theorem Chain.map_distance (f : V → W)
    (h : ∀ ⦃e a b⦄, R e a b → distance S (f a) (f b) ≤ 1) (x y : V) :
    distance S (f x) (f y) ≤ distance R x y := by
  apply le_iInf
  intro p
  induction p with
  | nil => simp [distance_self]
  | @cons a b c e step r ih =>
    change distance S (f a) (f c) ≤ ↑(r.length + 1)
    rw [Nat.cast_add,Nat.cast_one,add_comm]
    exact (triangle S (f a) (f b) (f c)).trans (add_le_add (h step) ih)

theorem Chain.map_diameter (f : V → W) (surj : Function.Surjective f)
    (h : ∀ ⦃e a b⦄, R e a b → distance S (f a) (f b) ≤ 1) :
    diameter S ≤ diameter R := by
  apply diameter_le.mpr
  intro x y
  obtain ⟨a,rfl⟩ := surj x
  obtain ⟨b,rfl⟩ := surj y
  exact (map_distance f h a b).trans (distance_le_diameter R _ _)

namespace DGraph
variable (D : DGraph V E) [Nonempty E] {a b : E}

omit [Nonempty E] in
theorem arc_le {x y : V} (arc : D.Arc x y) : D.distance x y ≤ 1 :=
  Chain.distance_one.mpr (.inr arc)

theorem line_arc : D.line.Arc a b ↔ D.head a = D.tail b := by
  constructor
  · rintro ⟨⟨⟨u,v⟩,h⟩,e⟩
    change (u,v) = (a,b) at e
    cases e
    exact h
  exact fun h => ⟨⟨(a,b),h⟩,rfl⟩

theorem line_distance_le (a b : E) :
    D.line.distance a b ≤ D.distance (D.head a) (D.tail b) + 1 := by
  by_cases ne : D.distance (D.head a) (D.tail b) = ⊤
  · simp [ne]
  obtain ⟨p,hp⟩ := Chain.realized (Chain.distance_finite.mp ne)
  have aux {u v : V} (q : D.DirectedWalk u v) (a : E)
      (ha : D.head a = u) (hb : D.tail b = v) : D.line.distance a b ≤ q.length + 1 := by
    induction q generalizing a with
    | nil =>
      have adj := D.line.arc_le (D.line_arc.mpr (ha.trans hb.symm))
      simpa [Chain.length,Chain.edges] using adj
    | @cons x y z e step r ih =>
      have he : D.head e = y := congrArg Prod.snd step
      have te : D.tail e = x := congrArg Prod.fst step
      have adj := D.line.arc_le (D.line_arc.mpr (ha.trans te.symm))
      change D.line.distance a b ≤ ↑(r.length + 1) + 1
      rw [Nat.cast_add,Nat.cast_one,add_comm _ (1 : ℕ∞)]
      exact (Chain.triangle _ a e b).trans (by
        exact add_le_add adj (ih e he hb))
  change (p.length : ℕ∞) = D.distance (D.head a) (D.tail b) at hp
  rw [← hp]
  exact aux p a rfl rfl

theorem line_distance (ne : a ≠ b) :
    D.line.distance a b = D.distance (D.head a) (D.tail b) + 1 := by
  refine le_antisymm (D.line_distance_le a b) ?_
  apply le_iInf
  intro p
  cases p with
  | nil => contradiction
  | @cons _ c _ e step r =>
    rw [D.line_arc.mp ⟨e,step⟩]
    have le : D.distance (D.tail c) (D.tail b) ≤ D.line.distance c b := by
      refine Chain.map_distance D.tail ?_ c b
      intro t u v ht
      apply D.arc_le
      rw [← D.line_arc.mp ⟨t,ht⟩]
      exact ⟨u,rfl⟩
    change _ ≤ ((r.length+1 : ℕ) : ℕ∞)
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (le.trans r.distance_le) _

theorem line_strong (s : D.Strong) : D.line.Strong := by
  intro a b
  apply (D.line.distance_finite a b).mp
  apply ne_top_of_le_ne_top _ (D.line_distance_le a b)
  obtain ⟨k,h⟩ := ENat.ne_top_iff_exists.mp ((D.distance_finite (D.head a) (D.tail b)).mpr (s _ _))
  rw [← h,← Nat.cast_one,← Nat.cast_add]
  exact ENat.coe_ne_top _

theorem strong_ends (s : D.Strong) :
    Function.Surjective D.tail ∧ Function.Surjective D.head := by
  obtain ⟨e⟩ := ‹Nonempty E›
  constructor
  · intro x
    obtain ⟨p⟩ := Chain.of_reach (s x (D.tail e))
    generalize h : D.tail e = y at p
    cases p with
    | nil => exact ⟨e,h⟩
    | cons a he _ => exact ⟨a,congrArg Prod.fst he⟩
  · intro x
    obtain ⟨p⟩ := Chain.of_reach (s (D.head e) x)
    by_cases z : p.length = 0
    · exact ⟨e,p.zero_endpoints z⟩
    obtain ⟨_,a,he,_⟩ := p.drop_last z
    exact ⟨a,congrArg Prod.snd he⟩

theorem line_lower (s : D.Strong) : D.diameter ≤ D.line.diameter := by
  apply Chain.map_diameter D.tail (D.strong_ends s).1
  intro e a b h
  apply D.arc_le
  rw [← D.line_arc.mp ⟨e,h⟩]
  exact ⟨a,rfl⟩

theorem line_upper : D.line.diameter ≤ D.diameter + 1 :=
  Chain.diameter_le.mpr fun a b => (D.line_distance_le a b).trans
    (add_le_add_left (Chain.distance_le_diameter _ _ _) _)

end DGraph
end Xu
