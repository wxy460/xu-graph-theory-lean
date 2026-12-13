import XuGraph.Chapter06.EdgeValues
import XuGraph.Chapter01.WhitneyStars
import XuGraph.Chapter01.EulerExamples

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]

theorem Simple.line_clique (s : G.Simple) (S : Finset E)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.line.Adj a b) : S.card ≤ G.maxDegree+1 := by
  rcases S.eq_empty_or_nonempty with t|⟨e,m⟩
  · simp [t]
  obtain ⟨x,y,_,p⟩ := Whitney.endpoints s e
  have side : ∀ a ∈ S, G.Inc a x ∨ G.Inc a y := by
    intro a r
    by_cases d : e = a
    · exact .inl (by simp [Inc,← d,p])
    exact ((G.line_adj p).mp (h e m a r d)).2
  by_cases t : ∀ a ∈ S, G.Inc a x
  · have j : S ⊆ G.incidentEdges x := fun a i => mem_filter.mpr ⟨mem_univ _,t a i⟩
    have l := Finset.card_le_card j
    rw [G.incident_card s.1] at l
    exact l.trans ((G.degree_top x).trans (Nat.le_succ _))
  push Not at t
  obtain ⟨f,u,v⟩ := t
  obtain ⟨z,q⟩ := Sym2.mem_iff_exists.mp ((side _ u).resolve_left v)
  have d : x ≠ z := by
    rintro rfl
    exact v (by simp [Inc,q])
  have g : ∀ a ∈ S, ¬G.Inc a y → G.ends a = s(x,z) := by
    intro a j b
    have w := (side a j).resolve_right b
    have n : f ≠ a := fun r => v (r.symm ▸ w)
    have i := ((G.line_adj q).mp (h f u a j n)).2.resolve_left b
    obtain ⟨b,p⟩ := Sym2.mem_iff_exists.mp w
    rw [p]
    rw [Inc,p,Sym2.mem_iff] at i
    rw [i.resolve_left d.symm]
  let T := S.filter fun a => ¬ G.Inc a y
  have one : T.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [T,mem_filter] at ha hb
    exact s.2 ((g a ha.1 ha.2).trans (g b hb.1 hb.2).symm)
  have j : S ⊆ G.incidentEdges y ∪ T := by
    intro a m
    by_cases i : G.Inc a y
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,i⟩))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨m,i⟩))
  have l := (Finset.card_le_card j).trans (card_union_le ..)
  rw [G.incident_card s.1] at l
  exact l.trans (Nat.add_le_add (G.degree_top _) one)

theorem Simple.line_top [Nonempty E] (s : G.Simple) :
    (asGraph G.line).maxDegree ≤ 2 * G.maxDegree - 2 := by
  refine sup'_le univ_nonempty _ ?_
  intro e _
  rw [asGraph_degree]
  obtain ⟨x,y,_,p⟩ := Whitney.endpoints s e
  have a := G.line_degree_add s p
  have b := G.degree_top x
  have c := G.degree_top y
  omega

theorem edge_brooks (s : G.Simple) (h : 3 ≤ G.maxDegree) : G.chiEdge ≤ 2*G.maxDegree-2 := by
  cases isEmpty_or_nonempty E with
  | inl t =>
    exact (chiEdge_le.mpr G.size_colorable).trans (by simp [size])
  | inr t =>
    rw [G.line_chi]
    let L := asGraph G.line
    have a : L.Simple := asGraph_simple _
    apply (Loopless.chi_le (G := L) a.1).mpr
    apply general_brooks a (Simple.line_top s) (by omega) _ (by omega)
    intro e full eq
    let H := L.component e
    have u := Simple.line_clique s H.verts.toFinset (by
      intro f i g j n
      apply (asGraph_adj G.line _ _).mp
      apply L.restrict_adj H ⟨f,Set.mem_toFinset.mp i⟩ ⟨g,Set.mem_toFinset.mp j⟩
      exact full.2 _ _ (fun z => n (congrArg Subtype.val z)))
    rw [Set.toFinset_card] at u
    change Fintype.card H.verts = _ at eq
    omega

end Xu.UGraph
