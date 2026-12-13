import XuGraph.Chapter06.CriticalSeparator
import XuGraph.Chapter01.EndBlock

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ} {H : Subgraph G.Inc}
  [Fintype E] [DecidableEq V]

theorem restrict_incident (G : UGraph V E) (H : Subgraph G.Inc) (x : H.verts) :
    ((G.restrict H).incidentEdges x).image Subtype.val ⊆ G.incidentEdges x.val := by
  rintro _ m
  obtain ⟨e,i,rfl⟩ := mem_image.mp m
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [Inc,← G.restrict_ends H e]
  exact Sym2.mem_map.mpr ⟨x,(mem_filter.mp i).2,rfl⟩

theorem Loopless.degree_restrict (l : G.Loopless) (H : Subgraph G.Inc) (x : H.verts) :
    (G.restrict H).degree x ≤ G.degree x.val := by
  have t := card_le_card (G.restrict_incident H x)
  rwa [card_image_of_injective _ Subtype.val_injective,
    (G.restrict H).incident_card (l.restrict H),G.incident_card l] at t

theorem Loopless.incident_full (l : G.Loopless) (x : H.verts)
    (d : G.degree x.val ≤ (G.restrict H).degree x) {e : E} (i : G.Inc e x.val) : e ∈ H.edges := by
  have h := G.restrict_incident H x
  have u := eq_of_subset_of_card_le h (by rw [card_image_of_injective _ Subtype.val_injective,
    (G.restrict H).incident_card (l.restrict H),G.incident_card l];exact d)
  have n : e ∈ G.incidentEdges x.val := mem_filter.mpr ⟨mem_univ _,i⟩
  rw [← u] at n
  obtain ⟨f,_,rfl⟩ := mem_image.mp n
  exact f.property

theorem Loopless.all_restrict (l : G.Loopless) (c : G.Connected)
    (d : ∀ x : H.verts, G.degree x.val ≤ (G.restrict H).degree x) :
    H.verts = Set.univ ∧ H.edges = Set.univ := by
  have a : H.verts = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    obtain ⟨x,i⟩ := H.nonempty
    induction c x v with
    | refl => exact i
    | @tail v w _ m ih =>
      obtain ⟨e,q⟩ := m
      have t := l.incident_full ⟨v,ih⟩ (d ⟨v,ih⟩) (e := e) (by change G.Inc e v;simp [Inc,q])
      exact H.closed t (by simp [Inc,q])
  refine ⟨a,Set.eq_univ_of_forall fun e => ?_⟩
  let x : H.verts := ⟨(G.ends e).out.1,by rw [a];trivial⟩
  exact l.incident_full x (d x) (G.ends e).out_fst_mem

variable [Fintype V]

theorem Critical.lower (h : G.Critical k) (x : V) : k-1 ≤ G.degree x :=
  h.degree_bound.trans (inf'_le G.degree (mem_univ x))

theorem HasChromaticNumber.max_bound (t : G.HasChromaticNumber k) : k ≤ G.maxDegree + 1 := by
  by_cases e : 2 ≤ k
  · obtain ⟨H,h⟩ := t.critical e
    obtain ⟨x⟩ := (G.restrict H).vertices
    have d := (h.lower x).trans ((Colorable.loopless t.1).degree_restrict H x)
    have u : G.degree x.val ≤ G.maxDegree := le_sup' G.degree (mem_univ _)
    omega
  omega

theorem HasChromaticNumber.subgraph_bound {m : ℕ} (t : G.HasChromaticNumber k)
    (d : ∀ H : Subgraph G.Inc, (G.restrict H).minDegree ≤ m) : k ≤ m+1 := by
  by_cases e : 2 ≤ k
  · obtain ⟨H,h⟩ := t.critical e
    have := h.degree_bound.trans (d H)
    omega
  omega

theorem Critical.whole (h : (G.restrict H).Critical k) (l : G.Loopless)
    (c : G.Connected) (d : G.maxDegree < k) :
    H.verts = Set.univ ∧ H.edges = Set.univ :=
  l.all_restrict c fun x => (show G.degree x.val ≤ G.maxDegree from le_sup' _ (mem_univ _)).trans
    ((Nat.le_sub_one_of_lt d).trans (h.lower _))

theorem HasChromaticNumber.extremal (t : G.HasChromaticNumber k) (c : G.Connected)
    (u : 2 ≤ k) (d : G.maxDegree < k) : G.Critical k := by
  have l := Colorable.loopless t.1
  obtain ⟨H,h⟩ := t.critical u
  obtain ⟨v,a⟩ := h.whole l c d
  have n : G.NoIsolates := by
    intro x
    let y : H.verts := ⟨x,by rw [v];trivial⟩
    obtain ⟨e,m⟩ := h.incident y
    refine ⟨e.val,?_⟩
    rw [Inc,← G.restrict_ends H e]
    exact Sym2.mem_map.mpr ⟨y,m,rfl⟩
  refine Critical.of_edges u t n ?_
  intro e
  let z : H.edges := ⟨e,by rw [a];trivial⟩
  obtain ⟨f,p⟩ := h.omit z
  let φ (x : V) : H.verts := ⟨x,by rw [v];trivial⟩
  refine ⟨f ∘ φ,?_⟩
  intro b i x y r
  let w : H.edges := ⟨b,by rw [a];trivial⟩
  exact p w (fun g => i (congrArg Subtype.val (show w = z from g))) (φ x) (φ y)
    ((G.restrict_endpoints H _ _ _).mpr r)

end Xu.UGraph
