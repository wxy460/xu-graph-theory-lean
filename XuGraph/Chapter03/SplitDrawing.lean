import XuGraph.Chapter03.EdgeSubdivision

namespace Xu.UGraph.Representation
open Set unitInterval Pieces
noncomputable section
variable {V E X : Type*} [TopologicalSpace X] {G : UGraph V E} (R : G.Representation X)

def arranged := R.oriented G.startAt G.finishAt G.at_pair

variable (S : Set E)

def splitPoint : (V ⊕ ↥S) ↪ X where
  toFun := Sum.elim R.point (fun e => R.arranged.curve e.val mid)
  inj' := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (R.point.injective h)
    · exact (R.arranged.avoids _ _ mid_inside _ h.symm).elim
    · exact (R.arranged.avoids _ _ mid_inside _ h).elim
    exact congrArg Sum.inr (Subtype.ext (R.arranged.unique _ _ mid_inside _ _ h).1)

theorem split_start (i : Pieces S) :
    R.splitPoint S (G.partStart S i) = R.arranged.curve (original i) (left i) := by
  rcases i with e|⟨e,_|_⟩
  · exact (R.arranged.curve e.val).source.symm
  · exact (R.arranged.curve e.val).source.symm
  rfl

theorem split_finish (i : Pieces S) :
    R.splitPoint S (G.partFinish S i) = R.arranged.curve (original i) (right i) := by
  rcases i with e|⟨e,_|_⟩
  · exact (R.arranged.curve e.val).target.symm
  · rfl
  exact (R.arranged.curve e.val).target.symm

def divided : (G.subdivide S).Representation X where
  point := R.splitPoint S
  first := G.partStart S
  last := G.partFinish S
  endpoints _ := rfl
  curve i := ((R.arranged.curve (original i)).subpath (left i) (right i)).cast
    (R.split_start S i) (R.split_finish S i)
  avoids := by
    rintro i t h (v|e) m
    · exact R.arranged.avoids (original i) _ (param_inside i h) v m
    have k := R.arranged.unique (original i) _ (param_inside i h) e.val mid m
    exact misses_mid i h (k.1.symm ▸ e.property) k.2
  unique := by
    intro i t h j u m
    obtain ⟨a,b⟩ := R.arranged.unique (original i) _ (param_inside i h) (original j) (param j u) m
    exact param_unique h a b

theorem divided_sub : (R.divided S).carrier ⊆ R.carrier := by
  have k := R.oriented_sub G.startAt G.finishAt G.at_pair
  rintro z (⟨v,rfl⟩|m)
  · rcases v with x|e
    · exact R.vertex_mem x
    exact k (R.arranged.edge_mem e.val mid)
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp m
  exact k (R.arranged.edge_mem (original i) (param i t))

end
end Xu.UGraph.Representation
