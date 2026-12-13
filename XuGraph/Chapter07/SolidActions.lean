import XuGraph.Chapter07.ProductAction
import XuGraph.Chapter03.PlatoClassification

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph.Representation
variable [Fintype V] [Fintype E] [DecidableEq V] {R : G.PlaneGraph}

theorem Plato.symmetric (p : R.Plato m n) : G.SymmetricGraph := by
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := p.flag_pair.onto_vertex x
    obtain ⟨b,rfl⟩ := p.flag_pair.onto_vertex y
    obtain ⟨i,_,_,h,_⟩ := p.correspondence p a b
    exact ⟨⟨i.vertex,i.adj⟩,h⟩
  intro e f
  let a (i : E) : G.Flag R.dual := ⟨_,i,_,FlagPair.top G i,FlagPair.top R.dual i⟩
  obtain ⟨i,_,_,_,h,_⟩ := p.correspondence p (a e) (a f)
  change i.edge e = f at h
  exact ⟨⟨i.vertex,i.adj⟩,(i.map_ends e).symm.trans (congrArg G.ends h)⟩

theorem Plato.not_bipartite (p : R.Plato m n) (o : Odd m) : ¬G.Bipartite := by
  intro b
  obtain ⟨f⟩ := R.dual.vertices
  obtain ⟨⟨x,q,c,t⟩,s⟩ := p.flag_pair.face f
  apply G.no_odd_of_bipartite b
  refine ⟨x,q,c,?_⟩
  have a : R.dual.vertexCuts f = q.edges.toFinset := by ext e;simp [t]
  rw [a,List.toFinset_card_of_nodup c.2.2] at s
  rwa [Chain.length,s]

end UGraph.Representation

theorem Solid.symmetric (s : Solid) : s.model.SymmetricGraph :=
  (s.realized).1.symmetric

theorem Solid.two_odd :
    ¬Solid.icosahedron.model.Bipartite ∧ ¬Solid.dodecahedron.model.Bipartite :=
  ⟨Solid.icosahedron.realized.1.not_bipartite ⟨1,rfl⟩,
    Solid.dodecahedron.realized.1.not_bipartite ⟨2,rfl⟩⟩

end
end Xu
