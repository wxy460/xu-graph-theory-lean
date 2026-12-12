import XuGraph.Chapter03.StarWires

namespace Xu.UGraph
open Set unitInterval
noncomputable section
variable {V J E : Type*} {G : UGraph V E} {K : Set ℂ}

def withWires (G : UGraph V E) (x y : J → V) : UGraph V (E ⊕ J) :=
  ⟨G.vertices,Sum.elim G.ends (fun i => s(x i, y i))⟩

namespace Representation
variable {R : G.PlaneGraph} [Finite V] [Finite E] [Fintype J]

theorem extend_wires (a : R.Accessible) (c : IsClosed K) (s : K ⊆ R.carrier) (P : Region K → V)
    (U : J → Region K) (y : J → V) (n : ∀ i, P (U i) ≠ y i) (b : R.Spokes P)
    (h : ∀ W, R.point (P W) ∈ closure W.points) (m : ∀ i, R.point (y i) ∈ closure (U i).points) :
    ∃ T : (G.withWires (P ∘ U) y).PlaneGraph, T.Accessible ∧ T.point = R.point ∧
      R.carrier ⊆ T.carrier ∧ T.Spokes P ∧ ∀ e, T.openArc (.inl e) = R.openArc e := by
  obtain ⟨p,v,w⟩ := make_wires c P U y n Finset.univ R a s b h m
  have f := fun i => v i (Finset.mem_univ i)
  have avoid (i : J) (t : I) (ht : t ∈ Ioo (0 : I) 1) (x : V) : p i t ≠ R.point x :=
    fun e => ((f i).2.1 t ht).2 (e.symm ▸ R.vertex_mem _)
  let T : (G.withWires (P ∘ U) y).PlaneGraph := {
    point := R.point
    first := Sum.elim R.first (P ∘ U)
    last := Sum.elim R.last y
    endpoints := by rintro (e|i);exact R.endpoints e;rfl
    curve := by rintro (e|i);exact R.curve e;exact p i
    avoids := by rintro (e|i);exact R.avoids e;exact avoid i
    unique := by
      rintro (e|i) t ht (d|j) u l
      · exact (R.unique _ _ ht _ _ l).imp_left (congrArg Sum.inl)
      · change R.curve e t = p j u at l
        rcases split_time u with rfl|rfl|k
        · exact (R.avoids _ _ ht _ (l.trans (p j).source)).elim
        · exact (R.avoids _ _ ht _ (l.trans (p j).target)).elim
        exact (((f j).2.1 u k).2 (l ▸ R.edge_mem _ _)).elim
      · change p i t = R.curve d u at l
        exact (((f i).2.1 t ht).2 (l.symm ▸ R.edge_mem _ _)).elim
      change p i t = p j u at l
      by_cases k : i = j
      · subst j;exact ⟨rfl,(f i).1 l⟩
      rcases split_time u with rfl|rfl|d
      · exact (avoid i t ht _ (l.trans (p j).source)).elim
      · exact (avoid i t ht _ (l.trans (p j).target)).elim
      exact (w i (Finset.mem_univ _) j (Finset.mem_univ _) k t ht u d l).elim }
  have sub : T.carrier ⊆ R.carrier ∪ ⋃ i, range (p i) := by
    rintro z (⟨x,rfl⟩|d)
    · exact .inl (R.vertex_mem _)
    obtain ⟨e|i,t,rfl⟩ := mem_iUnion.mp d
    · exact .inl (R.edge_mem e t)
    exact .inr (mem_iUnion.mpr ⟨i,t,rfl⟩)
  refine ⟨T,fun x => ((a x).union (RadialAccess.all _ (fun i => (f i).2.2 x))).mono sub,
    rfl,?_,?_,fun _ => rfl⟩
  · rintro z (⟨x,rfl⟩|d)
    · exact T.vertex_mem _
    obtain ⟨e,t,rfl⟩ := mem_iUnion.mp d
    exact T.edge_mem (.inl e) t
  intro A z g u
  have old (o : z ∈ R.carrier) :
      z = T.point (P A) ∨ ∃ e, (G.withWires (P ∘ U) y).Inc e (P A) ∧ z ∈ T.openArc e := by
    rcases b A z o u with l|⟨e,j,i⟩
    · exact .inl l
    exact .inr ⟨.inl e,j,i⟩
  rcases sub g with o|o
  · exact old o
  obtain ⟨i,t,rfl⟩ := mem_iUnion.mp o
  rcases split_time t with rfl|rfl|d
  · exact old ((p i).source.symm ▸ R.vertex_mem _)
  · exact old ((p i).target.symm ▸ R.vertex_mem _)
  rw [A.eq_of_mem _ u ((f i).2.1 t d).1]
  exact .inr ⟨.inr i,Sym2.mem_mk_left _ _,t,d,rfl⟩

end Representation
end
end Xu.UGraph
