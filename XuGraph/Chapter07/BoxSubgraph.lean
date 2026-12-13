import XuGraph.Chapter01.Operations
import XuGraph.Chapter01.Cartesian
import Mathlib.Logic.Equiv.Set

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Boxes

theorem image (i : V ↪ W) (j : E ↪ F) (h : ∀ e, H.ends (j e) = (G.ends e).map i) :
    ∃ L : Subgraph H.Inc, L.verts = Set.range i ∧ L.edges = Set.range j ∧
      G.Isomorphic (H.restrict L) := by
  haveI := G.vertices
  let L : Subgraph H.Inc :=
    ⟨Set.range i,Set.range j,Set.range_nonempty i,by
      rintro _ x ⟨e,rfl⟩ t
      rw [UGraph.Inc,h,Sym2.mem_map] at t
      obtain ⟨y,_,a⟩ := t
      exact ⟨y,a⟩⟩
  refine ⟨L,rfl,rfl,⟨⟨Equiv.ofInjective i i.injective,Equiv.ofInjective j j.injective,?_⟩⟩⟩
  intro e
  apply Sym2.map.injective (Subtype.val_injective (p := (· ∈ L.verts)))
  rw [H.restrict_ends,Sym2.map_map]
  exact h e

theorem directed_image (i : V ↪ W) (j : E ↪ F)
    (h : ∀ e, J.ends (j e) = (i (D.tail e), i (D.head e))) :
    ∃ L : Subgraph J.Inc, L.verts = Set.range i ∧ L.edges = Set.range j ∧
      D.Isomorphic (J.restrict L) := by
  haveI := D.vertices
  let L : Subgraph J.Inc :=
    ⟨Set.range i,Set.range j,Set.range_nonempty i,by
      rintro _ x ⟨e,rfl⟩ t
      simp only [DGraph.Inc,DGraph.tail,DGraph.head,h] at t
      exact t.elim (fun a => ⟨_,a⟩) (fun a => ⟨_,a⟩)⟩
  refine ⟨L,rfl,rfl,⟨⟨Equiv.ofInjective i i.injective,Equiv.ofInjective j j.injective,?_⟩⟩⟩
  intro e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst (h e))) (Subtype.ext (congrArg Prod.snd (h e)))

def pairMap (S : Set V) (T : Set W) : (↥S × ↥T) ↪ (V × W) :=
  ⟨fun z => (z.1.val,z.2.val),fun _ _ e =>
    Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))⟩

def edgeMap (S : Set V) (T : Set W) (A : Set E) (B : Set F) :
    ProductEdges S T A B ↪ ProductEdges V W E F :=
  (pairMap A T).sumMap (pairMap S B)

theorem subgraph (M : Subgraph G.Inc) (N : Subgraph H.Inc) :
    ∃ L : Subgraph (G.cartesian H).Inc, L.verts = Set.range (pairMap M.verts N.verts) ∧
      L.edges = Set.range (edgeMap M.verts N.verts M.edges N.edges) ∧
      ((G.restrict M).cartesian (H.restrict N)).Isomorphic ((G.cartesian H).restrict L) := by
  apply image
  rintro (⟨e,b⟩ | ⟨a,f⟩)
  · change (G.ends e.val).map (fun x => (x,b.val)) =
      (((G.restrict M).ends e).map (fun x => (x,b))).map (pairMap M.verts N.verts)
    rw [← G.restrict_ends M e,Sym2.map_map,Sym2.map_map]
    rfl
  · change (H.ends f.val).map (fun y => (a.val,y)) =
      (((H.restrict N).ends f).map (fun y => (a,y))).map (pairMap M.verts N.verts)
    rw [← H.restrict_ends N f,Sym2.map_map,Sym2.map_map]
    rfl

theorem directed_subgraph (M : Subgraph D.Inc) (N : Subgraph J.Inc) :
    ∃ L : Subgraph (D.cartesian J).Inc, L.verts = Set.range (pairMap M.verts N.verts) ∧
      L.edges = Set.range (edgeMap M.verts N.verts M.edges N.edges) ∧
      ((D.restrict M).cartesian (J.restrict N)).Isomorphic ((D.cartesian J).restrict L) := by
  apply directed_image
  rintro (⟨e,b⟩ | ⟨a,f⟩) <;> rfl

end Boxes

end
end Xu
