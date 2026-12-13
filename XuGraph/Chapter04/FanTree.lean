import XuGraph.Chapter04.FanInsert
import XuGraph.Chapter03.BranchPaths
import XuGraph.Chapter02.ForestSize

namespace Xu.Chain.Fan
open Finset
open scoped Classical
variable {V E : Type*} {x : V} {Y : Finset V} {k : ℕ}
variable {G : UGraph V E} (F : Fan G.step x Y k)

noncomputable def points := x :: (univ : Finset (Fin k)).toList.flatMap
  (fun i => (F.branch i).vertices.tail)

noncomputable def links := (univ : Finset (Fin k)).toList.flatMap (fun i => (F.branch i).edges)

theorem mem_points (v : V) : v ∈ F.points ↔ v = x ∨ ∃ i, v ∈ (F.branch i).vertices := by
  simp only [points,List.mem_cons,List.mem_flatMap,mem_toList,mem_univ,true_and]
  by_cases n : v = x
  · exact iff_of_true (.inl n) (.inl n)
  refine or_congr_right (exists_congr fun i => ?_)
  constructor
  · exact List.mem_of_mem_tail
  intro h
  rw [(F.branch i).first_tail] at h
  exact (List.mem_cons.mp h).resolve_left n

theorem mem_links (e : E) : e ∈ F.links ↔ ∃ i, e ∈ (F.branch i).edges := by
  simp [links]

theorem points_nodup : F.points.Nodup := by
  rw [points,List.nodup_cons,List.nodup_flatMap]
  have n : (univ : Finset (Fin k)).toList.Nodup := nodup_toList _
  refine ⟨?_,fun i _ => ((F.branch i).simple_tail (F.simple i)).2,n.imp ?_⟩
  · intro u
    obtain ⟨i,_,w⟩ := List.mem_flatMap.mp u
    exact ((F.branch i).simple_tail (F.simple i)).1 w
  intro i j t
  apply List.disjoint_left.mpr
  intro v a b
  have eq := F.separate i j t v (List.mem_of_mem_tail a) (List.mem_of_mem_tail b)
  exact ((F.branch i).simple_tail (F.simple i)).1 (eq ▸ a)

theorem links_nodup : F.links.Nodup := by
  have n : (univ : Finset (Fin k)).toList.Nodup := nodup_toList _
  have w : Compatible G.step G.ends := fun _ _ _ a => a
  exact List.nodup_flatMap.mpr ⟨fun i _ => (F.path w i).1,n.imp (fun {i j} t =>
    (F.branch i).edges_disjoint_at w (F.branch j) (F.simple i) (F.separate i j t))⟩

theorem link_count : F.links.length + 1 = F.points.length := by
  simp only [points,links,List.length_cons,List.length_flatMap,List.length_tail,length_vertices,
    Nat.add_sub_cancel,length]

noncomputable def support : Subgraph G.Inc where
  verts := ↑F.points.toFinset
  edges := ↑F.links.toFinset
  nonempty := ⟨x,List.mem_toFinset.mpr ((F.mem_points _).mpr (.inl rfl))⟩
  closed := by
    intro e z m w
    obtain ⟨i,h⟩ := (F.mem_links _).mp (List.mem_toFinset.mp m)
    exact List.mem_toFinset.mpr ((F.mem_points z).mpr (.inr
      ⟨i,(F.branch i).vertex_of_edge (ends := G.ends) (fun _ _ _ a => a) h w⟩))

theorem connected : (G.restrict F.support).Connected := by
  have u : x ∈ F.support.verts := List.mem_toFinset.mpr ((F.mem_points _).mpr (.inl rfl))
  have all (v : F.support.verts) :
      Relation.ReflTransGen (G.restrict F.support).Adj ⟨x,u⟩ v := by
    obtain ⟨v,m⟩ := v
    rcases (F.mem_points _).mp (List.mem_toFinset.mp m) with rfl|⟨i,w⟩
    · exact .refl
    obtain ⟨p,q,eq⟩ := (F.branch i).split_vertex w
    apply UGraph.walk_in_restrict p _ u m
    intro e l
    refine List.mem_toFinset.mpr ((F.mem_links _).mpr ⟨i,?_⟩)
    rw [eq,append_edges]
    exact List.mem_append_left _ l
  intro a b
  exact (Relation.ReflTransGen.symmetric (fun _ _ m => (G.restrict F.support).adj_symm m)
    (all a)).trans (all b)

theorem tree [Fintype V] [Fintype E] : (G.restrict F.support).Tree := by
  refine (G.restrict F.support).tree_size.mpr ⟨F.connected,?_⟩
  have v : (G.restrict F.support).order = F.points.toFinset.card :=
    by rw [UGraph.order,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq];exact Set.ncard_coe_finset _
  have e : (G.restrict F.support).size = F.links.toFinset.card :=
    by rw [UGraph.size,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq];exact Set.ncard_coe_finset _
  rw [v,e,List.toFinset_card_of_nodup F.links_nodup,
    List.toFinset_card_of_nodup F.points_nodup]
  exact F.link_count

end Xu.Chain.Fan
