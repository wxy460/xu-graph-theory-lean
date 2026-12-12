import XuGraph.Chapter02.ForestCuts
import XuGraph.Chapter01.BlockCount

namespace Xu.UGraph
variable {V E : Type*} (G : UGraph V E)

theorem restrict_cut (H : Subgraph G.Inc) (S : Set V) (e : H.edges) :
    e ∈ (G.restrict H).cut (Subtype.val ⁻¹' S) ↔ e.val ∈ G.cut S := by
  obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective ((G.restrict H).ends e)
  change s(x,y) = (G.restrict H).ends e at a
  have b : G.ends e.val = s(x.val,y.val) := (G.restrict_ends H e).symm.trans
    (congrArg (Sym2.map Subtype.val) a.symm)
  rw [(G.restrict H).sides a.symm,G.sides b]
  rfl

theorem forest_restrict (h : G.Forest) (H : Subgraph G.Inc) : (G.restrict H).Forest := by
  apply (G.restrict H).forest_iff_essential.mpr
  intro e
  obtain ⟨S,s⟩ := G.forest_iff_essential.mp h e.val
  refine ⟨Subtype.val ⁻¹' S,Set.ext fun f => ?_⟩
  rw [G.restrict_cut,s,Set.mem_singleton_iff,Set.mem_singleton_iff,Subtype.val_inj]

theorem connected_of_joined (H : Subgraph G.Inc) (full : G.Full H) (h : G.Joined H.verts) :
    (G.restrict H).Connected :=
  G.reach_of_joined (fun u : H.verts => u.val) (G.restrict H).Adj Subtype.property
    (fun x hx => ⟨⟨x,hx⟩,rfl⟩) Subtype.val_injective (G.full_adj H full) h

theorem component_connected (x : V) : (G.restrict (G.component x)).Connected := by
  apply G.connected_of_joined (G.component x) (fun _ h => h)
  have eq : (G.component x).verts = G.fiber (Quotient.mk G.related x) := by
    ext y
    exact ⟨fun r => Quotient.sound (s := G.related) (G.related.symm r),
      fun eq => G.related.symm (Quotient.exact eq)⟩
  rw [eq]
  exact G.fiber_joined _

theorem component_edge {u v x : V} {e : E} (a : G.ends e = s(u,v))
    (r : G.related.r x u) : e ∈ (G.component x).edges := by
  intro w m
  rw [Inc,a,Sym2.mem_iff] at m
  rcases m with rfl|rfl
  · exact r
  exact Relation.ReflTransGen.tail r ⟨e,a⟩

theorem forest_iff_components : G.Forest ↔ ∀ x, (G.restrict (G.component x)).Tree := by
  refine ⟨fun h x => ⟨G.component_connected x,G.forest_restrict h _⟩,?_⟩
  intro all
  apply G.forest_iff_essential.mpr
  intro e
  obtain ⟨⟨x,y⟩,a⟩ := Sym2.mk_surjective (G.ends e)
  change s(x,y) = G.ends e at a
  let H := G.component x
  let i : H.edges := ⟨e,G.component_edge a.symm (G.related.refl x)⟩
  obtain ⟨S,s⟩ := (G.restrict H).forest_iff_essential.mp (all x).2 i
  let U := Subtype.val '' S
  have eq : Subtype.val ⁻¹' U = S := Set.preimage_image_eq S Subtype.val_injective
  have iff (j : H.edges) : j.val ∈ G.cut U ↔ j.val = e := by
    rw [← G.restrict_cut H,eq,s,Set.mem_singleton_iff]
    exact Subtype.val_inj.symm
  refine ⟨U,Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ((iff i).mpr rfl))⟩
  rintro f ⟨u,⟨w,m,rfl⟩,v,n,r⟩
  let j : H.edges := ⟨f,G.component_edge r w.property⟩
  exact (iff j).mp ⟨_,⟨w,m,rfl⟩,v,n,r⟩

end Xu.UGraph
