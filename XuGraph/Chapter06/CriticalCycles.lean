import XuGraph.Chapter06.CriticalDegree
import XuGraph.Chapter01.CycleExistence
import XuGraph.Chapter03.CycleRegions

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x : V} {p : G.Walk x x}

theorem Forest.two_colors (h : G.Forest) : G.Colorable 2 := by
  apply colorable_two.mpr
  rintro ⟨v,q,d,b⟩
  exact h ⟨_,v,q,d,rfl⟩

theorem Critical.three_edges (h : G.Critical 3) (d : p.OddCycle) (e : E) :
    e ∈ p.edges := by
  by_contra m
  obtain ⟨c,b⟩ := h.omit e
  let S := p.edges.toFinset
  have color : (G.onEdges S).Colorable 2 := by
    refine ⟨c,?_⟩
    rintro v w ⟨a,u⟩
    exact b a.val (fun q => m ((show a.val = e from q) ▸ List.mem_toFinset.mp a.property)) v w u
  obtain ⟨q,r,j⟩ := G.restrict_edges p (F := S) fun _ i => List.mem_toFinset.mpr i
  apply colorable_two.mp color
  have eq : q.length = p.length := by rw [Chain.length,Chain.length,← j,List.length_map]
  refine ⟨_,q,⟨eq.symm ▸ d.1.1,?_,?_⟩,eq.symm ▸ d.2⟩
  · rw [r]
    exact d.1.2.1
  apply List.Nodup.of_map Subtype.val
  rw [j]
  exact d.1.2.2

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem CycleGraph.all_edges (h : G.CycleGraph) (s : G.Simple) :
    Chain.CycleEdges G.step univ := by
  obtain ⟨v,q,m,_,f⟩ := G.two_regular_spanning s h.1 h.2
  exact ⟨v,q,m,fun e => ⟨fun _ => f e,fun _ => mem_univ _⟩⟩

theorem CycleGraph.length (h : G.CycleGraph) (s : G.Simple) (t : p.IsCycle) :
    p.length = G.order := by
  have q : p.edges.toFinset = univ := G.cycle_subset_eq (h.all_edges s) (subset_univ _)
    ⟨_,p,t,fun _ => List.mem_toFinset⟩
  have b : p.length = G.size := by
    rw [Chain.length,← List.toFinset_card_of_nodup t.2.2,q,card_univ]
    rfl
  have := G.regular_count h.2
  omega

theorem CycleGraph.odd (h : G.CycleGraph) (s : G.Simple) :
    Chain.HasOddCycle G.step ↔ Odd G.order := by
  constructor
  · rintro ⟨x,p,d,t⟩
    rwa [h.length s d] at t
  obtain ⟨x,p,d,_⟩ := h.all_edges s
  intro a
  exact ⟨x,p,d,by rwa [h.length s d]⟩

theorem Loopless.max_colors (l : G.Loopless) : G.Colorable (G.maxDegree+1) :=
  l.chi_le.mp l.chi_spec.max_bound

theorem CycleGraph.three (h : G.CycleGraph) (s : G.Simple) (u : Odd G.order) :
    G.HasChromaticNumber 3 := by
  have a : G.maxDegree = 2 := by
    obtain ⟨x⟩ := G.vertices
    exact (sup'_le ⟨x,mem_univ x⟩ G.degree fun y _ => (h.2 y).le).antisymm
      ((h.2 x).symm.trans_le (le_sup' G.degree (mem_univ _)))
  have b := Loopless.max_colors (G := G) s.1
  rw [a] at b
  exact has_chi_succ.mpr ⟨b,fun c => colorable_two.mp c ((h.odd s).mpr u)⟩

theorem CycleGraph.even (h : G.CycleGraph) (s : G.Simple) (u : Even G.order) :
    G.HasChromaticNumber 2 := by
  obtain ⟨e,_⟩ := (h.all_edges s).nonempty
  have d : ¬Chain.HasOddCycle G.step := by rw [h.odd s]; exact Nat.not_odd_iff_even.mpr u
  exact has_chi_succ.mpr ⟨colorable_two.mpr d,fun ⟨_,t⟩ =>
    t _ _ ⟨e,(G.ends e).out_eq.symm⟩ (Subsingleton.elim _ _)⟩

theorem critical_three (s : G.Simple) :
    G.Critical 3 ↔ G.CycleGraph ∧ Odd G.order := by
  constructor
  · intro h
    obtain ⟨x,p,d⟩ := h.value.three.mp le_rfl
    have t : Chain.CycleEdges G.step univ :=
      ⟨_,p,d.1,fun e => ⟨fun _ => h.three_edges d e,fun _ => mem_univ _⟩⟩
    have reg : G.Regular 2 := fun v => le_antisymm ((G.cycle_degree t).2 v) (h.lower v)
    have a : G.CycleGraph := ⟨h.robust.block.1,reg⟩
    exact ⟨a,(a.odd s).mp ⟨_,p,d⟩⟩
  rintro ⟨h,d⟩
  have n : G.NoIsolates := by
    intro v
    have b : #(G.incidentEdges v) = 2 := (G.incident_card s.1 v).trans (h.2 v)
    obtain ⟨e,m⟩ := card_pos.mp (by omega : 0 < #(G.incidentEdges v))
    exact ⟨e,(mem_filter.mp m).2⟩
  apply Critical.of_edges (by decide) (h.three s d) n
  intro e
  obtain ⟨c,p⟩ := (G.cycle_erase_forest (h.all_edges s) (mem_univ e)).two_colors
  exact ⟨c,fun a t x y j => p x y ⟨⟨a,mem_erase.mpr ⟨t,mem_univ a⟩⟩,j⟩⟩

end Xu.UGraph
