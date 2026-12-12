import XuGraph.Chapter03.Apex
import XuGraph.Chapter03.ConeDegrees

namespace Xu.UGraph
open Set
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

def Outerplanar (G : UGraph V E) :=
  ∃ (R : G.PlaneGraph) (U : R.Face), R.ExteriorFace U ∧ ∀ v, R.touches U v

def Nonouterplanar (G : UGraph V E) := ¬G.Outerplanar

theorem Outerplanar.planar (h : G.Outerplanar) : G.Planar :=
  let ⟨R,_⟩ := h
  ⟨R⟩

theorem Outerplanar.restrict (h : G.Outerplanar) (B : Subgraph G.Inc) :
    (G.restrict B).Outerplanar := by
  obtain ⟨R,U,f,t⟩ := h
  exact ⟨R.restrict B,R.largerFace B U,fun b => f (b.subset (U.subset_parent _)),
    fun v => R.touches_restrict B U v (t v)⟩

theorem Representation.pull_sub (T : H.PlaneGraph) {φ : V ↪ W} {j : E ↪ F}
    (k : G.Preserves H φ j) : (T.pull k).carrier ⊆ T.carrier := by
  rintro z (⟨v,rfl⟩|h)
  · exact T.vertex_mem (φ v)
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
  exact T.edge_mem (j e) t

theorem Outerplanar.pull (h : H.Outerplanar) {φ : V ↪ W} {j : E ↪ F}
    (k : G.Preserves H φ j) : G.Outerplanar := by
  obtain ⟨R,U,f,t⟩ := h
  have q := U.subset_parent (R.pull_sub k)
  exact ⟨R.pull k,_,fun b => f (b.subset q),fun v => closure_mono q (t (φ v))⟩

variable [Finite V] [Finite E]

theorem outer_of_face {R : G.PlaneGraph} (U : R.Face) (h : ∀ v, R.touches U v) :
    G.Outerplanar :=
  ⟨R.turned U,_,(R.turned U).exterior_spec,
    fun v => R.turned_boundary U (R.vertex_mem v) (h v)⟩

theorem Planar.neighbor_outer (p : G.Planar) (J : Subgraph G.Inc) {x : V} (n : x ∉ J.verts)
    (a : ∀ v ∈ J.verts, G.Adj x v) : (G.restrict J).Outerplanar := by
  obtain ⟨R⟩ := p
  obtain ⟨U,_,b⟩ := R.neighbors_on_face J n
  exact outer_of_face U (fun v => b v (a v v.property))

theorem Outerplanar.apex (p : G.Outerplanar) : G.apex.Planar := by
  obtain ⟨R,U,_,a⟩ := p
  exact R.apex_planar U a

theorem outer_of_apex (p : G.apex.Planar) : G.Outerplanar := by
  let J := G.apex.offVertex none ⟨some G.vertices.some,by simp⟩
  have a : (G.apex.restrict J).Outerplanar := by
    apply p.neighbor_outer J (x := none) (fun h => h rfl)
    rintro (_|v) m
    · exact (m rfl).elim
    exact G.apex_link v
  let φ : V ↪ J.verts := ⟨fun x => ⟨some x,by change some x ≠ none;simp⟩,
    fun _ _ r => Option.some.inj (congrArg Subtype.val r)⟩
  have sub (e : E) : Sum.inl e ∈ J.edges := by
    intro v i
    change v ∈ Sym2.map some (G.ends e) at i
    rw [← G.at_pair,Sym2.map_mk,Sym2.mem_iff] at i
    change v ≠ none
    rcases i with rfl|rfl <;> simp
  let j : E ↪ J.edges := ⟨fun e => ⟨.inl e,sub e⟩,fun _ _ k => Sum.inl.inj (congrArg Subtype.val k)⟩
  apply a.pull (φ := φ) (j := j)
  intro e
  apply Sym2.map.injective Subtype.val_injective
  rw [Sym2.map_map,G.apex.restrict_ends]
  rfl

theorem outer_iff_apex (G : UGraph V E) : G.Outerplanar ↔ G.apex.Planar :=
  ⟨Outerplanar.apex,outer_of_apex⟩

omit [Finite V] [Finite E] in
theorem apex_map (φ : V ↪ W) (m : ∀ x y, x ≠ y → G.Adj x y → H.Adj (φ x) (φ y))
    (x y : Option V) (n : x ≠ y) (a : G.apex.Adj x y) :
    H.apex.Adj (x.map φ) (y.map φ) := by
  rcases x with _|x <;> rcases y with _|y
  · contradiction
  · exact H.apex_link _
  · exact H.apex.adj_symm (H.apex_link _)
  exact (H.apex_adj _ _).mpr (m x y (fun h => n (congrArg some h)) ((G.apex_adj _ _).mp a))

theorem Outerplanar.of_adj (p : H.Outerplanar) (φ : V ↪ W)
    (m : ∀ x y, x ≠ y → G.Adj x y → H.Adj (φ x) (φ y)) [Finite W] [Finite F] :
    G.Outerplanar :=
  outer_of_apex (p.apex.of_loopless_adj φ.optionMap (apex_map φ m))

end Xu.UGraph
