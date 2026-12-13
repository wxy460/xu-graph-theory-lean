import XuGraph.Chapter06.ListReserve
import XuGraph.Chapter06.PlaneBipLists

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ} {r x y z : V} {e f : E} {c : E → Fin k}
section

open Thomassen
variable [Fintype V] [Fintype E]

theorem Planar.extend_lists (p : G.Planar) (s : G.Simple)
    {L : V → Finset ℕ} (h : Frame G r x y L) :
    ∃ c, Fits G r L univ c := below (G.order + 1) _ (Nat.lt_succ_self _) s p h

theorem MaximalPlanar.triangle (p : G.MaximalPlanar) (n : 4 ≤ G.order) (r : V) :
    ∃ x y, G.Adj r x ∧ G.Adj r y ∧ G.Adj x y := by
  obtain ⟨l,m⟩ := Fary.get_belt p n r
  have t : 3 ≤ l.length := by rw [m.size p.1];exact p.degree_three n r
  rcases l with _|⟨x,_|⟨y,q⟩⟩
  · simp at t
  · simp at t
  exact ⟨x,y,(m.mem _).mp (by simp),(m.mem _).mp (by simp),(List.isChain_cons_cons.mp m.chain).1⟩

theorem MaximalPlanar.five_lists (p : G.MaximalPlanar) (n : 4 ≤ G.order) :
    G.ListColorable 5 := by
  intro L h
  obtain ⟨r⟩ := G.vertices
  obtain ⟨x,y,rx,ry,xy⟩ := p.triangle n r
  have ne := distinct_adj p.1 xy
  obtain ⟨i,u⟩ := Finset.card_pos.mp (lt_of_lt_of_le (show 0 < 5 by decide) (h r))
  obtain ⟨j,v,g⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i} : Finset ℕ).card < (L x).card by rw [Finset.card_singleton];exact lt_of_lt_of_le (by decide) (h x))
  obtain ⟨k,w,t⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (Finset.card_le_two (a := i) (b := j) |>.trans_lt (lt_of_lt_of_le (by decide) (h y)))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at t g
  let M (z : V) := if z = x then ({j} : Finset ℕ) else if z = y then {k}
    else if G.Adj r z then (L z).erase i else L z
  have a : Frame G r x y M := by
    refine ⟨rx,ry,xy,⟨j,k,Ne.symm t.2,by simp [M],by simp [M,ne.symm]⟩,?_⟩
    intro z _ m q
    have z0 := h z
    simp only [M,if_neg m,if_neg q]
    split
    · rename_i b
      refine ⟨?_,fun l => (l b).elim⟩
      by_cases c : i ∈ L z
      · rw [Finset.card_erase_of_mem c]
        omega
      rw [Finset.erase_eq_of_notMem c]
      omega
    exact ⟨by omega,fun _ => z0⟩
  have pick (z : V) (c : ℕ) (d : c ∈ M z) : c ∈ L z ∧ (G.Adj r z → c ≠ i) := by
    unfold M at d
    split at d
    · subst z
      rw [Finset.mem_singleton] at d
      subst c
      exact ⟨v,fun _ => g⟩
    split at d
    · subst z
      rw [Finset.mem_singleton] at d
      subst c
      exact ⟨w,fun _ => t.1⟩
    split at d
    · exact ⟨(Finset.mem_erase.mp d).2,fun _ => (Finset.mem_erase.mp d).1⟩
    exact ⟨d,fun o => absurd o (by assumption)⟩
  obtain ⟨c,q⟩ := p.2.1.extend_lists p.1 a
  have z (x : V) (m : x ≠ r) := pick x _ (q.pick _ trivial m)
  refine ⟨fun x => if x = r then i else c x,?_,?_⟩
  · intro x
    by_cases t : x = r
    · simpa [t] using u
    simpa [t] using (z x t).1
  intro x y d
  by_cases b : x = r
  · subst x
    have l := (distinct_adj p.1 d).symm
    simpa [l] using ((z y l).2 d).symm
  by_cases e : y = r
  · subst y
    simpa [b] using (z x b).2 (G.adj_symm d)
  simpa [b,e] using q.proper x trivial y trivial b e d

theorem Planar.simple_lists (p : G.Planar) (s : G.Simple) : G.ListColorable 5 := by
  by_cases b : 4 ≤ G.order
  · obtain ⟨_,F,H,i,t,j,g⟩ := (triangulates_iff s p).mpr (by omega)
    letI := Fintype.ofFinite F
    intro L r
    obtain ⟨c,k,d⟩ := t.five_lists b L r
    refine ⟨c,k,?_⟩
    rintro x y ⟨e,m⟩
    exact d _ _ ⟨_,(g e).trans m⟩
  exact ListPaint.greedy (R := G.Adj) (fun _ _ => G.adj_symm) (fun _ _ => distinct_adj s)
    fun x => (Finset.card_le_univ _).trans_lt
      (show G.order < 5 by omega)

end

theorem Planar.five_lists [Finite V] [Finite E] (p : G.Planar) (l : G.Loopless) :
    G.chiList ≤ 5 := by
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite {z : Sym2 V // z ∈ range G.ends ∧ ¬z.IsDiag}
  exact l.list_le.mpr (l.list_core.mpr ((G.simpleCore_minor.planar p).simple_lists G.simpleCore_simple))

end Xu.UGraph
