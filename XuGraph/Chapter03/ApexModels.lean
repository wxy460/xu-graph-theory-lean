import XuGraph.Chapter03.LiftClusters
import XuGraph.Chapter03.OuterBounds

namespace Xu.UGraph
open Set
variable {V W A E F D : Type*} {G : UGraph V E} {H : UGraph W F} {K : UGraph A D}

def apexSets (B : W → Set V) : Option W → Set (Option V)
  | none => {none}
  | some i => some '' B i

theorem MinorModel.apex {B : W → Set V} (m : G.MinorModel H B) :
    G.apex.MinorModel H.apex (apexSets B) := by
  constructor
  · rintro (_|v)
    · exact singleton_nonempty _
    exact (m.nonempty v).image _
  · rintro (_|v)
    · exact .singleton _ _
    exact (m.joined v).image (φ := some) (fun a b h => .inr ((G.apex_adj a b).mpr h))
  · rintro (_|i) (_|j) x a b
    · rfl
    · obtain ⟨v,_,rfl⟩ := b;contradiction
    · obtain ⟨v,_,rfl⟩ := a;contradiction
    obtain ⟨v,h,rfl⟩ := a
    obtain ⟨w,k,e⟩ := b
    obtain rfl := Option.some.inj e
    exact congrArg some (m.unique h k)
  have at_top (v : W) : G.apex.AdjSets (apexSets B none) (apexSets B (some v)) :=
    let ⟨x,i⟩ := m.nonempty v
    ⟨none,rfl,some x,mem_image_of_mem _ i,G.apex_link _⟩
  rintro (_|i) (_|j) h
  · obtain ⟨(e|v),t⟩ := h
    · simp [UGraph.apex,withPoint,← H.at_pair e] at t
    simp [UGraph.apex] at t
  · exact at_top j
  · exact (at_top i).symm
  obtain ⟨v,a,w,b,d⟩ := m.links ((H.apex_adj i j).mp h)
  exact ⟨_,mem_image_of_mem _ a,_,mem_image_of_mem _ b,(G.apex_adj _ _).mpr d⟩

theorem MinorOf.apex [Finite V] (h : H.MinorOf G) (s : H.Simple) : H.apex.MinorOf G.apex :=
  let ⟨_,m⟩ := h.model
  m.apex.minor (apex_simple s)

theorem Outerplanar.minor [Finite V] [Finite E] [Finite W] [Finite F] (p : G.Outerplanar)
    (m : H.MinorOf G) (s : H.Simple) : H.Outerplanar :=
  outer_of_apex (p.apex.minor (m.apex s))

theorem Joined.drop_apex {T : Set (Option V)} (h : G.apex.Joined T) (n : none ∉ T) :
    G.Joined (some ⁻¹' T) := by
  intro P s a i b j p
  apply h (fun u => u.elim False P) _ (some a) i (some b) j p
  rintro (_|x) u (_|y) v t
  · exact (n u).elim
  · exact (n u).elim
  · exact (n v).elim
  exact s x u y v ((G.apex_adj x y).mp t)

theorem MinorModel.drop_apex {B : W → Set (Option V)} (m : G.apex.MinorModel H B)
    (φ : A ↪ W) (a : ∀ i j, K.Adj i j → H.Adj (φ i) (φ j))
    (n : ∀ i, none ∉ B (φ i)) : G.MinorModel K (fun i => some ⁻¹' B (φ i)) := by
  refine ⟨?_,fun i => (m.joined _).drop_apex (n i),
    fun p q => φ.injective (m.unique p q),?_⟩
  · intro i
    obtain ⟨_|x,h⟩ := m.nonempty (φ i)
    · exact (n i h).elim
    exact ⟨x,h⟩
  intro i j h
  obtain ⟨_|x,p,_|y,q,t⟩ := m.links (a _ _ h)
  · exact (n i p).elim
  · exact (n i p).elim
  · exact (n j q).elim
  exact ⟨x,p,y,q,(G.apex_adj x y).mp t⟩

theorem MinorOf.omit_apex [Finite V] (h : H.MinorOf G.apex) (s : K.Simple)
    (f : ∀ v : W, ∃ φ : A ↪ W, (∀ i, φ i ≠ v) ∧ ∀ i j, K.Adj i j → H.Adj (φ i) (φ j)) :
    K.MinorOf G := by
  obtain ⟨B,m⟩ := h.model
  have q : ∃ v, ∀ j, none ∈ B j → j = v := by
    by_cases t : ∃ j, none ∈ B j
    · obtain ⟨j,w⟩ := t;exact ⟨j,fun _ p => m.unique p w⟩
    exact ⟨H.vertices.some,fun i r => (t ⟨i,r⟩).elim⟩
  obtain ⟨v,n⟩ := q
  obtain ⟨φ,b,a⟩ := f v
  exact (m.drop_apex φ a (fun i r => b i (n _ r))).minor s

end Xu.UGraph
