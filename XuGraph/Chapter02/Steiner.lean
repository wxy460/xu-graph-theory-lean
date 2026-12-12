import XuGraph.Chapter02.MinimumTrees
import XuGraph.Chapter02.ForestComponents
import XuGraph.Chapter02.Complexity

namespace Xu

namespace UGraph
open Finset
variable {V E W : Type*} (G : UGraph V E) (S : Set V) {F : Finset E}

def SteinerTree (F : Finset E) :=
  (G.onEdges F).Forest ∧ ∃ x ∈ S,
    ∀ y, y ∈ S ∨ (∃ e ∈ F, G.Inc e y) → (G.onEdges F).related.r x y

theorem steiner_connected (h : G.SteinerTree S F) :
    ∀ x ∈ S, ∀ y ∈ S, G.related.r x y := by
  obtain ⟨_,r,_,k⟩ := h
  exact fun x hx y hy => G.related.trans (G.related.symm (G.on_reach (k x (.inl hx))))
    (G.on_reach (k y (.inl hy)))

theorem steiner_all : G.SteinerTree Set.univ F ↔ G.SpanningTree F := by
  constructor
  · rintro ⟨a,x,_,k⟩
    exact ⟨fun y z => (G.onEdges F).related.trans
      ((G.onEdges F).related.symm (k y (.inl trivial))) (k z (.inl trivial)),a⟩
  intro t
  obtain ⟨x⟩ := G.vertices
  exact ⟨t.2,x,trivial,fun y _ => t.1 x y⟩

theorem steiner_exists [Fintype E] [Finite V] (ne : S.Nonempty) :
    (∃ F, G.SteinerTree S F) ↔ ∀ x ∈ S, ∀ y ∈ S, G.related.r x y := by
  classical
  refine ⟨fun ⟨_,h⟩ => G.steiner_connected S h,fun k => ?_⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨T,t⟩ := G.spanning_forest_exists
  let H := T.filter fun e => e ∈ (G.component x).edges
  have p : ∀ y, G.related.r x y → (G.onEdges H).related.r x y := by
    intro y h
    rw [← G.meets_iff_related.mp (G.same_components.mp t.2)] at h
    change Relation.ReflTransGen (G.onEdges T).Adj x y at h
    induction h with
    | refl => exact .refl
    | @tail u v _ a ih =>
      obtain ⟨i,eq⟩ := a
      have step := G.component_edge (e := i.val) (u := u) (v := v) eq (G.on_reach ih)
      exact Relation.ReflTransGen.tail ih ⟨⟨i.val,mem_filter.mpr ⟨i.property,step⟩⟩,eq⟩
  refine ⟨H,G.forest_mono t.1 (filter_subset _ _),x,hx,fun y m => p y ?_⟩
  rcases m with s|⟨e,h,i⟩
  · exact k x hx y s
  exact (mem_filter.mp h).2 y i

variable [AddCommMonoid W] [LinearOrder W] (w : E → W)

def MinimumSteinerTree (F : Finset E) :=
  G.SteinerTree S F ∧ ∀ H, G.SteinerTree S H → F.sum w ≤ H.sum w

theorem steiner_minimum_iff [Fintype E] [Finite V] (ne : S.Nonempty) :
    (∃ F, G.MinimumSteinerTree S w F) ↔ ∀ x ∈ S, ∀ y ∈ S, G.related.r x y := by
  classical
  rw [← G.steiner_exists S ne]
  refine ⟨fun ⟨F,h,_⟩ => ⟨F,h⟩,fun ⟨F,h⟩ => ?_⟩
  let A := univ.filter (G.SteinerTree S)
  obtain ⟨T,m,b⟩ := exists_min_image A (fun t => t.sum w)
    ⟨F,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨T,(mem_filter.mp m).2,fun t s => b t (mem_filter.mpr ⟨mem_univ _,s⟩)⟩

theorem steiner_spanning : G.MinimumSteinerTree Set.univ w F ↔ G.MinimumTree w F := by
  simp only [MinimumSteinerTree,MinimumTree,steiner_all]

end UGraph

namespace Complexity

noncomputable def encodeSteiner {n m : ℕ} (G : UGraph (Fin n) (Fin m)) (S : Set (Fin n))
    (k : ℕ) : Word := by
  classical
  exact List.replicate n true ++ [false] ++ encodeGraph G ++
    (List.finRange n).map (fun v => decide (v ∈ S)) ++ List.replicate k true

def steinerLanguage : Problem :=
  {x | ∃ (n m : ℕ) (G : UGraph (Fin n) (Fin m)) (S : Set (Fin n)) (k : ℕ),
    G.Simple ∧ S.Nonempty ∧ encodeSteiner G S k = x ∧ ∃ F, G.SteinerTree S F ∧ F.card ≤ k}

def SteinerNPComplete : Prop := NPComplete steinerLanguage

end Complexity
end Xu
