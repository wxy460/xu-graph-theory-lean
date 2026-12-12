import XuGraph.Chapter02.ForestSize
import XuGraph.Chapter01.OddCycleCounts

namespace Xu.UGraph
open Finset
open scoped symmDiff

variable {V E : Type*} (G : UGraph V E) {F H : Finset E} {S T : Set V} {x y : V}

def SpanningForest (F : Finset E) :=
  (G.onEdges F).Forest ∧ (G.onEdges F).components = G.components

def SpanningTree (F : Finset E) := (G.onEdges F).Tree

def MeetsCuts (F : Finset E) := ∀ S, (G.cut S).Nonempty → ∃ e ∈ F, e ∈ G.cut S

theorem cut_symmDiff (S T : Set V) : G.cut (S ∆ T) = G.cut S ∆ G.cut T := by
  ext e
  obtain ⟨⟨a,b⟩,p⟩ := Sym2.mk_surjective (G.ends e)
  change s(a,b) = G.ends e at p
  rw [Set.mem_symmDiff,G.sides p.symm,G.sides p.symm,G.sides p.symm,
    Set.mem_symmDiff,Set.mem_symmDiff]
  tauto

theorem forest_on_iff :
    (G.onEdges F).Forest ↔ ∀ e ∈ F, ∃ S, ∀ f ∈ F, f ∈ G.cut S ↔ f = e := by
  rw [forest_iff_essential]
  constructor
  · intro h e he
    obtain ⟨S,eq⟩ := h ⟨e,he⟩
    refine ⟨S,fun f hf => ?_⟩
    change (⟨f,hf⟩ : F) ∈ (G.onEdges F).cut S ↔ f = e
    rw [eq,Set.mem_singleton_iff,Subtype.mk.injEq]
  intro h i
  obtain ⟨S,hs⟩ := h i i.property
  refine ⟨S,Set.ext fun j => ?_⟩
  change j.val ∈ G.cut S ↔ j = i
  rw [hs j j.property,Subtype.val_inj]

theorem forest_mono (hf : (G.onEdges F).Forest) (sub : H ⊆ F) : (G.onEdges H).Forest := by
  rw [forest_on_iff] at *
  intro e me
  obtain ⟨S,h⟩ := hf e (sub me)
  exact ⟨S,fun i mi => h i (sub mi)⟩

theorem forest_insert [DecidableEq E] (hf : (G.onEdges F).Forest)
    (miss : ∀ e ∈ F, e ∉ G.cut S) {a : E} (cross : a ∈ G.cut S) :
    (G.onEdges (insert a F)).Forest := by
  rw [forest_on_iff] at hf ⊢
  intro e me
  rcases mem_insert.mp me with rfl | m
  · refine ⟨S,fun f mf => ?_⟩
    rcases mem_insert.mp mf with rfl|p
    · exact iff_of_true cross rfl
    exact iff_of_false (miss _ p) (fun h => miss _ p (h.symm ▸ cross))
  obtain ⟨U,h⟩ := hf _ m
  have ne : a ≠ e := fun t => miss _ m (t ▸ cross)
  by_cases mem : a ∈ G.cut U
  · refine ⟨U ∆ S,fun f mf => ?_⟩
    rw [G.cut_symmDiff,Set.mem_symmDiff]
    rcases mem_insert.mp mf with rfl | l
    · simp [cross,mem,ne]
    simp [miss _ l,h _ l]
  refine ⟨U,fun f mf => ?_⟩
  rcases mem_insert.mp mf with rfl | l
  · exact iff_of_false mem ne
  exact h _ l

theorem on_reach (h : (G.onEdges F).related.r x y) : G.related.r x y :=
  Relation.ReflTransGen.mono (r := (G.onEdges F).Adj) (p := G.Adj)
    (fun _ _ ⟨i,e⟩ => ⟨i.val,e⟩) h

theorem meets_iff_related :
    G.MeetsCuts F ↔ (G.onEdges F).related = G.related := by
  constructor
  · intro all
    apply Setoid.ext
    intro u v
    refine ⟨G.on_reach,fun r => ((G.onEdges F).reach_iff_cut u v).mpr ?_⟩
    intro S hu hv
    obtain ⟨e,m,c⟩ := all S ((G.reach_iff_cut u v).mp r S hu hv)
    exact ⟨⟨e,m⟩,c⟩
  intro eq S cut
  obtain ⟨e,x,hx,y,hy,a⟩ := cut
  have r : (G.onEdges F).related.r x y := by
    rw [eq]
    exact Relation.ReflTransGen.single ⟨e,a⟩
  obtain ⟨i,m⟩ := ((G.onEdges F).reach_iff_cut x y).mp r S hx hy
  exact ⟨i,i.property,m⟩

theorem components_eq_of_meets (h : G.MeetsCuts F) :
    (G.onEdges F).components = G.components := by
  rw [components,components,G.meets_iff_related.mp h]

theorem same_components [Finite V] :
    (G.onEdges F).components = G.components ↔ G.MeetsCuts F := by
  classical
  refine ⟨fun eq => ?_,G.components_eq_of_meets⟩
  letI := Fintype.ofFinite (Quotient (G.onEdges F).related)
  letI := Fintype.ofFinite (Quotient G.related)
  let P : Quotient (G.onEdges F).related → Quotient G.related :=
    Quotient.map id (fun _ _ h => G.on_reach h)
  have onto : Function.Surjective P := Quotient.map_surjective _ Function.surjective_id
  have inj := ((Fintype.bijective_iff_surjective_and_card P).mpr
    ⟨onto,by simpa only [components,Nat.card_eq_fintype_card] using eq⟩).1
  apply G.meets_iff_related.mpr
  apply Setoid.ext
  intro a b
  exact ⟨G.on_reach,fun h => Quotient.exact (s := (G.onEdges F).related)
    (inj (a₁ := Quotient.mk _ a) (a₂ := Quotient.mk _ b) (Quotient.sound (s := G.related) h))⟩

theorem extend_forest [Fintype E] (h : (G.onEdges H).Forest) :
    ∃ F, H ⊆ F ∧ G.SpanningForest F := by
  classical
  let A := univ.filter fun F => H ⊆ F ∧ (G.onEdges F).Forest
  have m : H ∈ A := mem_filter.mpr ⟨mem_univ _,Finset.Subset.refl _,h⟩
  obtain ⟨F,mem,mx⟩ := exists_max_image A card ⟨H,m⟩
  obtain ⟨sub,hf⟩ := (mem_filter.mp mem).2
  refine ⟨F,sub,hf,G.components_eq_of_meets ?_⟩
  rintro S ⟨a,c⟩
  by_contra! miss
  have larger : insert a F ∈ A := mem_filter.mpr ⟨mem_univ _,sub.trans (subset_insert _ _),
    G.forest_insert hf miss c⟩
  have no : a ∉ F := fun l => miss _ l c
  exact (not_le_of_gt (card_lt_card (ssubset_insert no))) (mx _ larger)

theorem spanning_forest_exists [Fintype E] : ∃ F, G.SpanningForest F := by
  obtain ⟨F,_,hf⟩ := G.extend_forest (H := ∅) (G.forest_on_iff.mpr (by simp))
  exact ⟨F,hf⟩

theorem tree_of_spanning_forest (h : G.SpanningForest F) (c : G.Connected) :
    G.SpanningTree F := ⟨(G.onEdges F).connected_iff_one.mpr
      (h.2.trans (G.connected_iff_one.mp c)),h.1⟩

theorem spanning_tree_iff [Fintype E] : (∃ F, G.SpanningTree F) ↔ G.Connected := by
  constructor
  · rintro ⟨F,h⟩ x y
    exact G.on_reach (h.1 x y)
  intro c
  obtain ⟨F,h⟩ := G.spanning_forest_exists
  exact ⟨F,G.tree_of_spanning_forest h c⟩

theorem spanning_tree_iff_cut [Fintype E] :
    (∃ F, G.SpanningTree F) ↔
      ∀ S : Set V, S.Nonempty → Sᶜ.Nonempty → (G.cut S).Nonempty :=
  G.spanning_tree_iff.trans G.connected_iff_cut

theorem spanning_size [Fintype V] (h : G.SpanningForest F) :
    F.card + G.components = G.order := by
  have eq := (G.onEdges F).forest_size.mp h.1
  rwa [h.2,UGraph.size,Fintype.card_coe] at eq

end Xu.UGraph
