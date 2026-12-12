import XuGraph.Chapter03.PermutationGraph

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {σ : Equiv.Perm V} {a b : V} {A B : Set V}

def RimSymmetry (G : UGraph V E) (C : Finset E) (σ : Equiv.Perm V) :=
  ∀ x y, (G.onEdges C).Adj x y ↔ (G.onEdges C).Adj (σ x) (σ y)

namespace Prism

theorem layers_disjoint (S T : Set V) : Disjoint (Prod.mk false '' S) (Prod.mk true '' T) := by
  exact disjoint_left.mpr fun _ ⟨_,_,h⟩ ⟨_,_,i⟩ => Bool.false_ne_true (congrArg Prod.fst (h.trans i.symm))

theorem match_off (m : G.Middle (σ a) (σ b) A) :
    (G.permutationGraph σ).AdjSets (Prod.mk true '' A) (Prod.mk false '' ({a,b} : Set V)ᶜ) := by
  obtain ⟨v,i⟩ := m.1
  obtain ⟨x,rfl⟩ := σ.surjective v
  have k : x ∉ ({a,b} : Set V) := by
    rintro (rfl|rfl)
    · exact m.2.1 i
    exact m.2.2.1 i
  exact ⟨_,mem_image_of_mem _ i,_,mem_image_of_mem _ k,
    (G.permutationGraph σ).adj_symm ⟨.inr x,rfl⟩⟩

theorem broken_rim [Finite V] (n : a ≠ b) (e : G.Adj a b) (j : G.Joined univ)
    (r : G.Joined ({a,b} : Set V)ᶜ) (m : G.Middle (σ a) (σ b) A)
    (l : G.Middle (σ a) (σ b) B) (d : Disjoint A B) :
    (biclique (Fin 3)).MinorOf (G.permutationGraph σ) := by
  let K := G.permutationGraph σ
  let S : Set V := {a,b}
  have o : Sᶜ.Nonempty := by
    obtain ⟨_,_,_,⟨v,i,_⟩,_⟩ := match_off m
    exact ⟨v,i⟩
  have u : G.Joined S := by
    simpa [S,pair_comm b a] using (Joined.singleton G a).of_edge (Joined.singleton G b) (adj_singletons e)
  have f : G.AdjSets S Sᶜ := Joined.link (by rwa [union_compl_self]) (insert_nonempty _ _) o disjoint_compl_right
  have a' := m.image (copy true) (H := K) (fun _ _ a => (same G σ true _ _).mpr a)
  have b' := l.image (copy true) (H := K) (fun _ _ a => (same G σ true _ _).mpr a)
  apply Cluster.six
    (A := ⟨_,(show S.Nonempty from insert_nonempty _ _).image _,joined σ u false⟩)
    (B := ⟨_,a'.1,a'.2.2.2.1⟩) (C := ⟨_,b'.1,b'.2.2.2.1⟩)
    (X := Cluster.one K (true,σ a)) (Y := Cluster.one K (true,σ b))
    (Z := ⟨_,o.image _,joined σ r false⟩)
  · exact layers_disjoint _ _
  · exact layers_disjoint _ _
  · exact d.image (copy true).injective.injOn (subset_univ _) (subset_univ _)
  · exact disjoint_singleton_left.mpr (fun h => σ.injective.ne n (Prod.mk.inj h).2)
  · exact disjoint_singleton_left.mpr fun ⟨_,_,h⟩ => Bool.false_ne_true (congrArg Prod.fst h)
  · exact disjoint_singleton_left.mpr fun ⟨_,_,h⟩ => Bool.false_ne_true (congrArg Prod.fst h)
  · exact ⟨disjoint_singleton_right.mpr fun ⟨_,_,h⟩ => Bool.false_ne_true (congrArg Prod.fst h),
      _,mem_image_of_mem _ (mem_insert _ _),_,rfl,.inr a,rfl⟩
  · exact ⟨disjoint_singleton_right.mpr fun ⟨_,_,h⟩ => Bool.false_ne_true (congrArg Prod.fst h),
      _,mem_image_of_mem _ (mem_insert_of_mem _ rfl),_,rfl,.inr b,rfl⟩
  · obtain ⟨x,i,y,k,q⟩ := f
    exact ⟨(show Disjoint S Sᶜ from disjoint_compl_right).image (copy false).injective.injOn (subset_univ _) (subset_univ _),
      _,mem_image_of_mem _ i,_,mem_image_of_mem _ k,(same G σ false _ _).mpr q⟩
  · exact ⟨disjoint_singleton_right.mpr a'.2.1,a'.2.2.2.2.1.symm⟩
  · exact ⟨disjoint_singleton_right.mpr a'.2.2.1,a'.2.2.2.2.2.symm⟩
  · exact ⟨(layers_disjoint _ _).symm,match_off m⟩
  · exact ⟨disjoint_singleton_right.mpr b'.2.1,b'.2.2.2.2.1.symm⟩
  · exact ⟨disjoint_singleton_right.mpr b'.2.2.1,b'.2.2.2.2.2.symm⟩
  exact ⟨(layers_disjoint _ _).symm,match_off l⟩

variable [Fintype V] [Finite E] {C : Finset E}

theorem forward (s : G.Simple) (j : G.Joined univ) (c : G.HamiltonEdges C)
    (p : (G.permutationGraph σ).Planar) (e : (G.onEdges C).Adj a b) :
    (G.onEdges C).Adj (σ a) (σ b) := by
  by_contra k
  obtain ⟨⟨i,m⟩,t⟩ := e
  have v : G.Adj a b := ⟨i,t⟩
  have n := distinct_adj s v
  obtain ⟨A,B,l,r,d,_⟩ := hamilton_split c.spans (σ.injective.ne n) k
  have f : ∀ x y, (G.onEdges C).Adj x y → G.Adj x y := by
    rintro x y ⟨e,h⟩
    exact ⟨e.val,h⟩
  exact p.no_wagner.2 (broken_rim n v j (c.joined_off m t n) (l.mono f) (r.mono f) d)

theorem necessary (s : G.Simple) (j : G.Joined univ) (c : G.HamiltonEdges C)
    (p : (G.permutationGraph σ).Planar) : G.RimSymmetry C σ := by
  intro x y
  refine ⟨forward s j c p,fun a => ?_⟩
  simpa using forward s j c (swap p) a

end Prism
end Xu.UGraph
