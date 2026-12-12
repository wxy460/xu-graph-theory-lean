import XuGraph.Chapter01.LineDiameter
import XuGraph.Chapter01.Degrees

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) [Nonempty E]

theorem line_loop (a : E) : D.line.Arc a a ↔ D.Loop a :=
  D.line_arc.trans eq_comm

theorem line_incident (loopless : ∀ a, ¬ D.Loop a) (x : V) :
    Disjoint {a | D.head a = x} {a | D.tail a = x} ∧
    (∀ a b, D.Inc a x → D.Inc b x →
      (D.line.Arc a b ↔ (D.head a = x ∧ D.tail b = x) ∨
        (D.tail a = x ∧ D.head b = x ∧ D.Opposite a b))) := by
  refine ⟨Set.disjoint_left.mpr (fun a ha hb => loopless a ((show D.tail a = x from hb).trans
    (show D.head a = x from ha).symm)),?_⟩
  intro a b ha hb
  rw [D.line_arc]
  constructor
  · intro e
    by_cases c : D.head a = x
    · exact .inl ⟨c,e.symm.trans c⟩
    have t := ha.resolve_right c
    have u := hb.resolve_left (fun f => c (e.trans f))
    have ne : a ≠ b := fun eq => c ((congrArg D.head eq).trans u)
    exact .inr ⟨t,u,ne,Prod.ext (t.trans u.symm) e⟩
  · rintro (⟨h,t⟩ | ⟨_,_,_,e⟩)
    · exact h.trans t.symm
    exact congrArg Prod.snd e

def oppositePair : DGraph Bool Bool := ⟨inferInstance,fun a => (a,!a)⟩

theorem opposite_exception :
    oppositePair.Connected ∧ (∀ a, ¬ oppositePair.Loop a) ∧
    oppositePair.tail false = false ∧ oppositePair.head true = false ∧
    oppositePair.line.Arc false true ∧ oppositePair.line.Arc true false := by
  refine ⟨?_,?_,rfl,rfl,oppositePair.line_arc.mpr rfl,oppositePair.line_arc.mpr rfl⟩
  · intro x y
    cases x <;> cases y
    · exact .refl
    · exact .single (.inl ⟨false,rfl⟩)
    · exact .single (.inl ⟨true,rfl⟩)
    · exact .refl
  · intro a
    cases a <;> unfold Loop <;> decide

theorem line_connected_iff [Nontrivial E] (h : D.Connected) :
    D.line.Strong ↔ D.Strong := by
  refine ⟨fun s => ?_,D.line_strong⟩
  have tails (x : V) : ∃ a, D.tail a = x := by
    obtain ⟨e⟩ := ‹Nonempty E›
    rcases Relation.ReflTransGen.cases_tail (h (D.tail e) x) with eq | ⟨z,_,a⟩
    · exact ⟨e,eq.symm⟩
    rcases a with ⟨b,hb⟩ | ⟨b,hb⟩
    · obtain ⟨c,ne⟩ := exists_ne b
      rcases (s b c).cases_head with eq | ⟨a,adj,_⟩
      · exact (ne eq.symm).elim
      exact ⟨a,(D.line_arc.mp adj).symm.trans (congrArg Prod.snd hb)⟩
    · exact ⟨b,congrArg Prod.fst hb⟩
  intro x y
  obtain ⟨a,rfl⟩ := tails x
  obtain ⟨b,rfl⟩ := tails y
  have p := s a b
  induction p with
  | refl => exact .refl
  | @tail u v _ adj ih =>
    apply ih.tail
    rw [← D.line_arc.mp adj]
    exact ⟨u,rfl⟩

theorem single_arc_exception :
    (singleArc false true).Connected ∧ (singleArc false true).line.Strong ∧
    ¬(singleArc false true).Strong := by
  refine ⟨?_,fun a b => by cases a; cases b; exact .refl,?_⟩
  · intro x y
    cases x <;> cases y
    · exact .refl
    · exact .single (.inl ⟨(),rfl⟩)
    · exact .single (.inr ⟨(),rfl⟩)
    · exact .refl
  · intro s
    obtain ⟨a,h⟩ := ((singleArc false true).strong_ends s).1 true
    cases h

variable [Fintype E]

theorem line_order : D.line.order = D.size := rfl

variable [DecidableEq V] [DecidableEq E]

theorem line_out (a : E) : D.line.outDegree a = D.outDegree (D.head a) := by
  unfold outDegree
  rw [← card_filter,← card_filter]
  apply card_bij (fun p _ => p.val.2)
  · intro p hp
    have e : p.val.1 = a := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,p.property.symm.trans (congrArg D.head e)⟩
  · intro p hp q hq e
    exact Subtype.ext (Prod.ext ((show p.val.1 = a from (mem_filter.mp hp).2).trans
      (show q.val.1 = a from (mem_filter.mp hq).2).symm) e)
  · intro b hb
    exact ⟨⟨(a,b),(mem_filter.mp hb).2.symm⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem line_in (a : E) : D.line.inDegree a = D.inDegree (D.tail a) := by
  unfold inDegree
  rw [← card_filter,← card_filter]
  apply card_bij (fun p _ => p.val.1)
  · intro p hp
    have e : p.val.2 = a := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,p.property.trans (congrArg D.tail e)⟩
  · intro p hp q hq e
    exact Subtype.ext (Prod.ext e ((show p.val.2 = a from (mem_filter.mp hp).2).trans
      (show q.val.2 = a from (mem_filter.mp hq).2).symm))
  · intro b hb
    exact ⟨⟨(b,a),(mem_filter.mp hb).2⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem line_regular {d : ℕ} (h : D.Regular d) : D.line.Regular d := by
  intro a
  exact ⟨(D.line_out a).trans (h _).1,(D.line_in a).trans (h _).2⟩

theorem line_size [Fintype V] :
    D.line.size = ∑ x, D.outDegree x * D.inDegree x := by
  rw [← D.line.degree_sums.1]
  simp_rw [D.line_out,inDegree,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm (s := (univ : Finset V))]
  simp

end Xu.DGraph
