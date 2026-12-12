import XuGraph.Chapter02.LeafPaths
import XuGraph.Chapter02.RootedDistances
import XuGraph.Chapter01.LineDistance

namespace Xu.UGraph
open Finset
variable {V E W I : Type*} (G : UGraph V E) {x y : V}

theorem trail_distance (h : G.Forest) (p : G.Walk x y) (t : p.Trail) :
    G.distance x y = p.length := by
  obtain ⟨q,l⟩ := Chain.realized (show Nonempty (G.Walk x y) from ⟨p⟩)
  have r := (q.simple_path (ends := G.ends) (fun _ _ _ a => a) (q.shortest_simple l)).1
  exact l.symm.trans (congrArg (fun w : G.Walk x y => (w.length : ℕ∞)) (G.forest_unique h q p r t))

theorem iso_diameter {G : UGraph V E} {H : UGraph W I} (h : G.Isomorphic H) :
    G.diameter = H.diameter := by
  obtain ⟨p⟩ := h
  apply le_antisymm
  · apply Chain.map_diameter p.vertex.symm p.vertex.symm.surjective
    intro e x y a
    apply Chain.distance_one.mpr
    right
    apply (p.adj _ _).mpr
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact ⟨e,a⟩
  apply Chain.map_diameter p.vertex p.vertex.surjective
  intro e x y a
  exact Chain.distance_one.mpr (Or.inr ((p.adj _ _).mp ⟨e,a⟩))

noncomputable def deletePoint (x : V) (n : ({x}ᶜ : Set V).Nonempty) :=
  G.restrict (Subgraph.induced G.Inc {x}ᶜ n)

theorem same_deletion {G : UGraph V E} {H : UGraph V I}
    (s : G.Simple) (t : H.Simple) (n : ({x}ᶜ : Set V).Nonempty)
    (a : ∀ u v, u ≠ x → v ≠ x → (G.Adj u v ↔ H.Adj u v)) :
    (G.deletePoint x n).Isomorphic (H.deletePoint x n) := by
  let L := Subgraph.induced G.Inc {x}ᶜ n
  let R := Subgraph.induced H.Inc {x}ᶜ n
  apply (iso_iff (G.simple_restrict s L).2 (H.simple_restrict t R).2).mpr
  refine ⟨Equiv.refl ↥({x}ᶜ : Set V),fun u v => ?_⟩
  exact ⟨fun b => H.full_adj R (fun _ z => z) _ _
    ((a _ _ u.property v.property).mp (G.restrict_adj L _ _ b)),
    fun b => G.full_adj L (fun _ z => z) _ _
    ((a _ _ u.property v.property).mpr (H.restrict_adj R _ _ b))⟩

theorem longest_diameter (h : G.Tree) (p : G.Walk x y) (m : p.MaximalLength) :
    G.diameter = p.length := by
  have t := (p.simple_path (ends := G.ends) (fun _ _ _ a => a) m.1).1
  refine le_antisymm (Chain.diameter_le.mpr fun u v => ?_)
    ((G.trail_distance h.2 p t).symm.trans_le (Chain.distance_le_diameter _ _ _))
  obtain ⟨q,nd,_⟩ := (Classical.choice (Chain.of_reach (R := G.step) (h.1 u v))).erase_repetitions
  exact q.distance_le.trans (ENat.coe_le_coe.mpr (m.2 q nd))

end Xu.UGraph

namespace Xu.TreeDeletion
open Finset

def host : UGraph (Fin 4) (Fin 4) :=
  ⟨inferInstance,![s(0,1),s(1,2),s(2,3),s(1,3)]⟩

def line : Finset (Fin 4) := {0,1,2}
def star : Finset (Fin 4) := {0,1,3}

theorem trees : host.SpanningTree line ∧ host.SpanningTree star := by
  have center : ∀ i, (host.onEdges star).related.r 1 i := by
    intro i
    fin_cases i
    · exact Relation.ReflTransGen.single ⟨⟨0,by decide⟩,Sym2.eq_swap⟩
    · exact .refl
    · exact Relation.ReflTransGen.single ⟨⟨1,by decide⟩,rfl⟩
    exact Relation.ReflTransGen.single ⟨⟨3,by decide⟩,rfl⟩
  have span : ∀ i, (host.onEdges line).related.r 1 i := by
    have b : (host.onEdges line).related.r 1 2 :=
      Relation.ReflTransGen.single ⟨⟨1,by decide⟩,rfl⟩
    intro i
    fin_cases i
    · exact Relation.ReflTransGen.single ⟨⟨0,by decide⟩,Sym2.eq_swap⟩
    · exact .refl
    · exact b
    exact Relation.ReflTransGen.tail b ⟨⟨2,by decide⟩,rfl⟩
  exact ⟨host.small_span (fun x y => (host.onEdges line).related.trans
    ((host.onEdges line).related.symm (span x)) (span y)) (by decide),
    host.small_span (fun x y => (host.onEdges star).related.trans
    ((host.onEdges star).related.symm (center x)) (center y)) (by decide)⟩

theorem deleted_iso (n : ({3}ᶜ : Set (Fin 4)).Nonempty) :
    ((host.onEdges line).deletePoint 3 n).Isomorphic ((host.onEdges star).deletePoint 3 n) := by
  apply UGraph.same_deletion ((host.onEdges line).forest_simple trees.1.2)
    ((host.onEdges star).forest_simple trees.2.2)
  have eq : ∀ u v : Fin 4, u ≠ 3 → v ≠ 3 →
      ((∃ e ∈ line, host.ends e = s(u,v)) ↔ (∃ e ∈ star, host.ends e = s(u,v))) := by decide +kernel
  intro u v a b
  simpa only [UGraph.Adj,UGraph.onEdges,Subtype.exists,exists_prop] using eq u v a b

theorem diameters : (host.onEdges line).diameter = 3 ∧ (host.onEdges star).diameter = 2 := by
  let L := host.onEdges line
  let S := host.onEdges star
  let p : L.Walk 0 3 := .cons ⟨0,by decide⟩ rfl (.cons ⟨1,by decide⟩ rfl
    (.cons ⟨2,by decide⟩ rfl (.nil _)))
  let q : S.Walk 0 2 := .cons ⟨0,by decide⟩ rfl (.cons ⟨1,by decide⟩ rfl (.nil _))
  have l : L.distance 0 3 = 3 := L.trail_distance trees.1.2 p (by
    simp [Chain.Trail,p,Chain.edges,Subtype.ext_iff])
  have t : S.distance 0 2 = 2 := S.trail_distance trees.2.2 q (by
    simp [Chain.Trail,q,Chain.edges,Subtype.ext_iff])
  have bound : ∀ i, S.distance 1 i ≤ 1 := by
    intro i
    apply Chain.distance_one.mpr
    fin_cases i
    · exact .inr ⟨⟨0,by decide⟩,Sym2.eq_swap⟩
    · exact .inl rfl
    · exact .inr ⟨⟨1,by decide⟩,rfl⟩
    exact .inr ⟨⟨3,by decide⟩,rfl⟩
  refine ⟨le_antisymm ?_ (l.symm.trans_le (Chain.distance_le_diameter L.step 0 3)),
    le_antisymm ?_ (t.symm.trans_le (Chain.distance_le_diameter S.step 0 2))⟩
  · have le := Chain.diameter_bound (R := L.step) (fun x y => Chain.of_reach (trees.1.1 x y))
    simpa using le
  apply Chain.diameter_le.mpr
  intro i j
  exact (Chain.triangle S.step i 1 j).trans (add_le_add
    ((S.distance_symm i 1).trans_le (bound i)) (bound j))

theorem counterexample : host.Connected ∧ host.SpanningTree line ∧ host.SpanningTree star ∧
    (∃ n, ((host.onEdges line).deletePoint 3 n).Isomorphic
      ((host.onEdges star).deletePoint 3 n)) ∧
    (host.onEdges line).diameter ≠ (host.onEdges star).diameter := by
  have n : ({3}ᶜ : Set (Fin 4)).Nonempty := ⟨0,by decide⟩
  exact ⟨host.spanning_tree_iff.mp ⟨_,trees.1⟩,trees.1,trees.2,⟨n,deleted_iso n⟩,by
    rw [diameters.1,diameters.2];norm_num⟩

end Xu.TreeDeletion
