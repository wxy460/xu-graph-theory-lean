import XuGraph.Chapter05.MatchingDegree
import XuGraph.Chapter05.Factors

namespace Xu.Ports
open Set
variable {X Y E : Type*} [Nonempty X] [Nonempty Y] (L : E → X) (R : E → Y)

def graph : UGraph (X ⊕ Y) E := ⟨inferInstance,fun e => s(.inl (L e),.inr (R e))⟩

def sides : (graph L R).Sides where
  X := range Sum.inl
  Y := range Sum.inr
  xne := range_nonempty _
  yne := range_nonempty _
  apart := disjoint_iff_inter_eq_empty.mpr range_inl_inter_range_inr
  total := by
    rintro (x|y)
    · exact .inl ⟨_,rfl⟩
    exact .inr ⟨_,rfl⟩
  cross := fun _ => ⟨_,⟨_,rfl⟩,_,⟨_,rfl⟩,rfl⟩

omit [Nonempty X] in
theorem free (M : Set E) : (graph L R).FreeEdges M ↔ InjOn L M ∧ InjOn R M := by
  constructor
  · intro h
    exact ⟨fun e a f b k => h a b (x := .inl (L e)) (by simp [UGraph.Inc,graph])
      (by simp [UGraph.Inc,graph,k]),fun e a f b k => h a b (x := .inr (R e))
      (by simp [UGraph.Inc,graph]) (by simp [UGraph.Inc,graph,k])⟩
  rintro ⟨i,j⟩ e a f b (x|y) u v <;> simp [UGraph.Inc,graph] at u v
  · exact i a b (u.symm.trans v)
  exact j a b (u.symm.trans v)

omit [Nonempty X] in
theorem hits (T : Set (X ⊕ Y)) : (graph L R).Hits T ↔
    ∀ e, Sum.inl (L e) ∈ T ∨ Sum.inr (R e) ∈ T := by
  simp only [UGraph.Hits,UGraph.Inc,graph,Sym2.mem_iff]
  refine forall_congr' fun e => ⟨?_,fun h => h.elim (fun m => ⟨_,m,.inl rfl⟩)
    fun m => ⟨_,m,.inr rfl⟩⟩
  rintro ⟨x,m,rfl|rfl⟩
  · exact .inl m
  exact .inr m

theorem perfect (M : Set E) : (graph L R).PerfectMatching M ↔
    (∀ x, ∃! e, e ∈ M ∧ L e = x) ∧ (∀ y, ∃! e, e ∈ M ∧ R e = y) := by
  rw [UGraph.perfect_at (sides L R).no_loops,Sum.forall]
  simp [UGraph.Inc,graph,eq_comm]

variable [Fintype E] [DecidableEq X] [DecidableEq Y]

omit [Nonempty X] in
theorem degree_X (x : X) :
    (graph L R).degree (.inl x) = Nat.card {e : E // L e = x} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp [UGraph.degree,graph,UGraph.multiplicity]

omit [Nonempty X] in
theorem degree_Y (y : Y) :
    (graph L R).degree (.inr y) = Nat.card {e : E // R e = y} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.card_filter]
  simp [UGraph.degree,graph,UGraph.multiplicity]

omit [Nonempty X] in
theorem regular {k : ℕ} (a : ∀ x, Nat.card {e : E // L e = x} = k)
    (b : ∀ y, Nat.card {e : E // R e = y} = k) : (graph L R).Regular k := by
  rintro (x|y)
  · exact (degree_X L R x).trans (a x)
  exact (degree_Y L R y).trans (b y)

end Xu.Ports
