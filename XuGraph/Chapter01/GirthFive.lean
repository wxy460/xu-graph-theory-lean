import XuGraph.Chapter01.GirthFour
import XuGraph.Chapter01.Kings
import XuGraph.Chapter01.PetersenLine
import XuGraph.Chapter01.WalkExamples

namespace Xu.UGraph
open Finset
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : UGraph V E) {k : ℕ}

local instance adjDecision : DecidableRel G.Adj := fun x y =>
  inferInstanceAs (Decidable (∃ e, G.ends e = s(x,y)))

def commonSet (x y : V) := univ.filter fun z => G.Adj x z ∧ G.Adj y z

def CommonRule :=
  ∀ x y : V, x ≠ y → #(G.commonSet x y) = if G.Adj x y then 0 else 1

theorem common_girth (s : G.Simple) (h : G.CommonRule) : 5 ≤ Chain.girth G.step := by
  refine le_iInf fun i => ?_
  obtain ⟨n,x,p,hp,rfl⟩ := i
  suffices 5 ≤ p.length from ENat.coe_le_coe.mpr this
  have low := G.simple_cycle_lower s p hp
  by_contra! lt
  cases p with
  | nil => exact (show ¬ 3 ≤ 0 by decide) low
  | @cons _ a _ e he q =>
    change 3 ≤ q.length+1 at low
    change q.length+1 < 5 at lt
    cases q with
    | nil => exact (show ¬ 3 ≤ 1 by decide) low
    | @cons _ b _ f hf r =>
      change 3 ≤ r.length+1+1 at low
      change r.length+1+1 < 5 at lt
      have ax : G.Adj x a := ⟨e,he⟩
      have ab : G.Adj a b := ⟨f,hf⟩
      have mem : a ∈ G.commonSet x b := mem_filter.mpr ⟨mem_univ _,ax,G.adj_symm ab⟩
      have bx : b ≠ x := by
        have nr : r.vertices.Nodup := (List.nodup_cons.mp hp.2.1).2
        exact r.simple_endpoints nr (by omega)
      have cnt := h x b bx.symm
      cases r with
      | nil => exact (show ¬ 3 ≤ 2 by decide) low
      | @cons _ c _ g hg t =>
        change t.length+1+1+1 < 5 at lt
        cases t with
        | nil =>
          rw [if_pos (G.adj_symm (show G.Adj b x from ⟨g,hg⟩))] at cnt
          exact (card_pos.mpr ⟨_,mem⟩).ne cnt.symm
        | @cons _ d _ j hj w =>
          change w.length+1+1+1+1 < 5 at lt
          have eq := w.zero_endpoints (by omega)
          subst d
          have mc : c ∈ G.commonSet x b :=
            mem_filter.mpr ⟨mem_univ _,G.adj_symm ⟨j,hj⟩,g,hg⟩
          have le : #(G.commonSet x b) ≤ 1 := by split at cnt <;> omega
          have ac := card_le_one_iff.mp le mem mc
          exact (List.nodup_cons.mp hp.2.1).1 (List.mem_cons_of_mem _ (List.mem_cons.mpr (.inl ac)))

theorem common_diameter (h : G.CommonRule) (miss : ∃ x y, x ≠ y ∧ ¬G.Adj x y) :
    G.diameter = 2 := by
  apply le_antisymm
  · apply Chain.diameter_le.mpr
    intro x y
    rw [Chain.distance_two]
    by_cases eq : x = y
    · exact .inl eq
    by_cases a : G.Adj x y
    · exact .inr (.inl a)
    have c := h x y eq
    rw [if_neg a] at c
    obtain ⟨z,m⟩ := card_pos.mp (show 0 < #(G.commonSet x y) by omega)
    exact .inr (.inr ⟨z,(mem_filter.mp m).2.1,G.adj_symm (mem_filter.mp m).2.2⟩)
  obtain ⟨x,y,ne,n⟩ := miss
  apply (ENat.add_one_le_iff (m := 1) (by decide)).mpr
  exact lt_of_not_ge fun le =>
    n ((Chain.distance_one.mp ((Chain.distance_le_diameter G.step x y).trans le)).resolve_left ne)

theorem common_regular_girth (s : G.Simple) (reg : G.Regular k) (h : G.CommonRule)
    (a : ∃ x y, G.Adj x y) (small : G.order < 2 * (1+(k-1)+(k-1)^2)) :
    Chain.girth G.step = 5 := by
  apply le_antisymm _ (G.common_girth s h)
  by_contra! big
  obtain ⟨x,y,xy⟩ := a
  have six : (6:ℕ∞) ≤ Chain.girth G.step :=
    (ENat.add_one_le_iff (m := 5) (by decide)).mpr big
  have b := G.edge_bound (g := 6) (r := 2) s reg xy six (by decide)
  simp only [sum_range_succ,sum_range_zero,pow_zero,pow_one,zero_add] at b
  exact small.not_ge b

theorem pentagon : (cycleGraph 4).Simple ∧ (cycleGraph 4).Regular 2 ∧
    Chain.girth (cycleGraph 4).step = 5 ∧ (cycleGraph 4).diameter = 2 := by
  have s : (cycleGraph 4).Simple := by unfold Simple Loop Function.Injective;decide +kernel
  have d : (cycleGraph 4).Regular 2 := by unfold Regular;decide +kernel
  have h : (cycleGraph 4).CommonRule := by unfold CommonRule;decide +kernel
  refine ⟨s,d,(cycleGraph 4).common_regular_girth s d h ⟨0,1,0,rfl⟩ (by decide),?_⟩
  exact (cycleGraph 4).common_diameter h ⟨0,2,by decide,by decide +kernel⟩

set_option maxHeartbeats 1800000 in
theorem petersen_girth : petersen.Simple ∧ petersen.Regular 3 ∧
    Chain.girth petersen.step = 5 ∧ petersen.diameter = 2 := by
  have d : petersen.Regular 3 := by unfold Regular;decide +kernel
  have h : petersen.CommonRule := by unfold CommonRule;decide +kernel
  refine ⟨Petersen.simple,d,petersen.common_regular_girth Petersen.simple d h
    ⟨(false,0),(false,1),(0,0),rfl⟩ (by decide),?_⟩
  exact petersen.common_diameter h ⟨(false,0),(false,2),by decide,by decide +kernel⟩

end Xu.UGraph
