import XuGraph.Chapter03.InnerWires

namespace Xu.UGraph.Representation
open Set unitInterval
noncomputable section
universe u v w
variable {V : Type u} {J : Type w} {K : Set ℂ}

def Spokes {E : Type v} {G : UGraph V E} (R : G.PlaneGraph) (P : Region K → V) :=
  ∀ U z, z ∈ R.carrier → z ∈ U.points → z = R.point (P U) ∨
    ∃ e, G.Inc e (P U) ∧ z ∈ R.openArc e

theorem make_wires (c : IsClosed K) (P : Region K → V) (U : J → Region K) (y : J → V)
    (n : ∀ i, P (U i) ≠ y i) (S : Finset J) [Finite V] :
    ∀ {E : Type v} {G : UGraph V E} [Finite E] (R : G.PlaneGraph),
    R.Accessible → K ⊆ R.carrier → R.Spokes P →
    (∀ W, R.point (P W) ∈ closure W.points) → (∀ i, R.point (y i) ∈ closure (U i).points) →
    ∃ p : ∀ i, Path (R.point (P (U i))) (R.point (y i)),
      (∀ i ∈ S, Function.Injective (p i) ∧
        (∀ t ∈ Ioo (0 : I) 1, p i t ∈ (U i).points ∧ p i t ∉ R.carrier) ∧
        ∀ x, RadialAccess (range (p i)) (R.point x)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ t ∈ Ioo (0 : I) 1, ∀ u ∈ Ioo (0 : I) 1, p i t ≠ p j u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun R _ _ _ _ _ => ⟨fun _ => Path.segment _ _,by simp,by simp⟩
  | @insert i S hi ih =>
    intro E G f R a s b h m
    obtain ⟨W,j,d⟩ := R.child_closure c s (U i) (m i)
    obtain ⟨p,k,l,w⟩ := a.inner_wire (n i) W (local_touch s j (h _) (b _)) d
    have free : ∀ t ∈ Ioo (0 : I) 1, p t ∉ R.carrier := fun t g => W.outside (l t g)
    let T := R.insertPath p free (fun _ _ _ => @k _ _)
    have r : R.carrier ⊆ T.carrier := by
      rintro z (⟨x,rfl⟩|g)
      · exact T.vertex_mem _
      obtain ⟨e,t,rfl⟩ := mem_iUnion.mp g
      exact T.edge_mem (some e) t
    have z : T.carrier ⊆ R.carrier ∪ p '' Ioo (0 : I) 1 := by
      rintro z (⟨x,rfl⟩|g)
      · exact .inl (R.vertex_mem _)
      obtain ⟨e,t,rfl⟩ := mem_iUnion.mp g
      cases e with
      | some e => exact .inl (R.edge_mem e t)
      | none =>
        rcases split_time t with rfl|rfl|o
        · exact .inl (p.source.symm ▸ R.vertex_mem _)
        · exact .inl (p.target.symm ▸ R.vertex_mem _)
        exact .inr ⟨t,o,rfl⟩
    have acc : T.Accessible := fun x =>
      ((a x).union (w x)).mono (z.trans (union_subset_union_right _ (image_subset_range _ _)))
    have sp : T.Spokes P := by
      intro A x o u
      rcases z o with g|⟨t,g,rfl⟩
      · rcases b A x g u with e|⟨e,q,v⟩
        · exact .inl e
        exact .inr ⟨some e,q,v⟩
      rw [A.eq_of_mem _ u (j (l t g))]
      exact .inr ⟨none,Sym2.mem_mk_left _ _,t,g,rfl⟩
    obtain ⟨q,v,g⟩ := ih T acc (s.trans r) sp h m
    let q' : ∀ j, Path (R.point (P (U j))) (R.point (y j)) := q
    refine ⟨Function.update q' i p,?_,?_⟩
    · intro x o
      rcases Finset.mem_insert.mp o with rfl|u
      · rw [Function.update_self]
        exact ⟨k,fun t e => ⟨j (l t e),free t e⟩,w⟩
      rw [Function.update_of_ne (ne_of_mem_of_not_mem u hi)]
      exact ⟨(v x u).1,fun t e => ((v x u).2.1 t e).imp_right (fun d j => d (r j)),(v x u).2.2⟩
    intro x ox y oy ne t ht u hu
    rcases Finset.mem_insert.mp ox with rfl|hx <;> rcases Finset.mem_insert.mp oy with rfl|hy
    · exact (ne rfl).elim
    · rw [Function.update_self,Function.update_of_ne ne.symm]
      exact fun e => ((v _ hy).2.1 u hu).2 (e ▸ (show p t ∈ T.carrier from T.edge_mem none t))
    · rw [Function.update_self,Function.update_of_ne ne]
      exact fun e => ((v _ hx).2.1 t ht).2 (e.symm ▸ (show p u ∈ T.carrier from T.edge_mem none u))
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hx hi),
      Function.update_of_ne (ne_of_mem_of_not_mem hy hi)]
    exact g x hx y hy ne t ht u hu

end
end Xu.UGraph.Representation
