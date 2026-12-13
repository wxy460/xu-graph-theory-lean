import XuGraph.Chapter06.Chromatic
import XuGraph.Chapter05.EquitableMatchings

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

noncomputable def chiEdge (G : UGraph V E) := sInf {k | G.EdgeColorable k}

theorem EdgeColorable.mono (h : G.EdgeColorable k) (le : k ≤ m) : G.EdgeColorable m := by
  obtain ⟨c,p⟩ := h
  exact ⟨fun e => (c e).castLE le,fun e f a h => p e f a (Fin.ext (congrArg (@Fin.val m) h))⟩

theorem size_colorable [Fintype E] (G : UGraph V E) : G.EdgeColorable G.size :=
  ⟨Fintype.equivFin E,fun _ _ a => (Fintype.equivFin E).injective.ne a.1⟩

theorem edge_line (G : UGraph V E) (k : ℕ) : G.EdgeColorable k ↔ G.line.Colorable k := by
  constructor
  · rintro ⟨c,p⟩
    exact ⟨.mk c fun h => p _ _ h⟩
  rintro ⟨c⟩
  exact ⟨c,fun _ _ => c.valid⟩

theorem edge_is_line (G : UGraph V E) :
    G.HasChromaticIndex k ↔ G.line.chromaticNumber = k := by
  rw [le_antisymm_iff,SimpleGraph.chromaticNumber_le_iff_colorable,
    SimpleGraph.le_chromaticNumber_iff_colorable,← G.edge_line]
  exact and_congr_right fun _ => ⟨fun t _ h => t ((G.edge_line _).mpr h),
    fun t m h => t m ((G.edge_line _).mp h)⟩

theorem HasChromaticIndex.unique (t : G.HasChromaticIndex k) : G.chiEdge = k :=
  (Nat.sInf_le t.1).antisymm (t.2 (Nat.sInf_mem ⟨k,t.1⟩))

theorem chiEdge_spec [Finite E] (G : UGraph V E) : G.HasChromaticIndex G.chiEdge := by
  letI := Fintype.ofFinite E
  have n : {k | G.EdgeColorable k}.Nonempty := ⟨_,G.size_colorable⟩
  exact ⟨Nat.sInf_mem n,fun _ h => Nat.sInf_le h⟩

theorem chiEdge_le [Finite E] : G.chiEdge ≤ k ↔ G.EdgeColorable k :=
  ⟨fun h => EdgeColorable.mono G.chiEdge_spec.1 h,fun c => G.chiEdge_spec.2 c⟩

theorem line_chi [Nonempty E] (G : UGraph V E) : G.chiEdge = (asGraph G.line).chi := by
  simp only [chiEdge,chi,EdgeColorable,EdgeColoring,Colorable,Proper,asGraph_adj,line]

theorem HasChromaticIndex.onto (t : G.HasChromaticIndex k) (p : G.EdgeColoring k c) :
    Function.Surjective c :=
  (SimpleGraph.chromaticNumber_eq_iff_forall_surjective ((G.edge_line _).mp t.1)).mp
    (G.edge_is_line.mp t) (.mk c fun h => p _ _ h)

theorem edge_iff_classes : G.EdgeColoring k c ↔ G.EdgeClasses c := by
  constructor
  · intro p i e h f g x a b
    by_contra d
    exact p e f ⟨d,x,a,b⟩ ((show c e = i from h).trans (Eq.symm g))
  rintro p e f ⟨d,x,a,b⟩ q
  exact d (p (c f) q rfl a b)

theorem edge_iff_matching (l : G.Loopless) :
    G.EdgeColoring k c ↔ ∀ i, colorClass c i = ∅ ∨ G.Matching (colorClass c i) := by
  constructor
  · intro p i
    by_cases t : colorClass c i = ∅
    · exact .inl t
    refine .inr ⟨l,nonempty_iff_ne_empty.mpr t,?_⟩
    intro e h f g _ a
    exact p e f a ((show c e = i from h).trans (Eq.symm g))
  intro p e f a q
  have i : e ∈ colorClass c (c f) := q
  have t := (p _).resolve_left (nonempty_iff_ne_empty.mp ⟨e,i⟩)
  exact t.2.2 _ i f rfl a.1 a

theorem HasChromaticIndex.matches (t : G.HasChromaticIndex k) (l : G.Loopless)
    (p : G.EdgeColoring k c) (i : Fin k) : G.Matching (colorClass c i) :=
  ((edge_iff_matching l).mp p i).resolve_left (nonempty_iff_ne_empty.mp (t.onto p i))

theorem edge_partition :
    G.EdgeColorable k ↔ ∃ M : Fin k → Set E, G.MatchingPartition M := by
  constructor
  · rintro ⟨_,p⟩
    exact ⟨_,(edge_iff_classes.mp p).partition⟩
  rintro ⟨M,h⟩
  choose c m using fun e => (h.2 e).exists
  refine ⟨c,?_⟩
  rintro e f ⟨d,x,a,b⟩ p
  exact d (h.1 (c f) (p ▸ m e) (m f) a b)

theorem EdgeColoring.incident (p : G.EdgeColoring k c) (x : V) :
    InjOn c {e | G.Inc e x} :=
  fun _ i _ j h => (edge_iff_classes.mp p) _ h rfl i j

variable [Fintype E] [DecidableEq V]

theorem EdgeColoring.degree (p : G.EdgeColoring k c) (l : G.Loopless) (x : V) :
    G.degree x ≤ k := by
  rw [← G.incident_card l]
  have h := Finset.card_image_of_injOn (s := G.incidentEdges x) (f := c)
    (fun e a f b => p.incident x (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2)
  rw [← h]
  simpa using Finset.card_le_univ ((G.incidentEdges x).image c)

variable [Fintype V]

theorem Loopless.edge_lower (l : G.Loopless) : G.maxDegree ≤ G.chiEdge := by
  obtain ⟨_,p⟩ := G.chiEdge_spec.1
  exact Finset.sup'_le (Finset.univ_nonempty_iff.mpr G.vertices) _ (fun x _ => EdgeColoring.degree p l x)

theorem Sides.edge_koenig (b : G.Sides) : G.chiEdge = G.maxDegree := by
  refine le_antisymm (chiEdge_le.mpr ?_) b.no_loops.edge_lower
  obtain ⟨_,p⟩ := b.classes le_rfl
  exact ⟨_,edge_iff_classes.mpr p⟩

theorem Bipartite.edge_koenig (b : G.Bipartite) : G.chiEdge = G.maxDegree := by
  obtain ⟨_,t⟩ := b
  exact (Sides.ofPart t).edge_koenig

def ClassOne (G : UGraph V E) := G.Simple ∧ G.chiEdge = G.maxDegree

def ClassTwo (G : UGraph V E) := G.Simple ∧ G.chiEdge = G.maxDegree + 1

theorem Bipartite.class_one (b : G.Bipartite) (s : G.Simple) : G.ClassOne :=
  ⟨s,b.edge_koenig⟩

end Xu.UGraph
