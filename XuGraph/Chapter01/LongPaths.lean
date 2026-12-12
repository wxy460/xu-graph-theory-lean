import XuGraph.Chapter01.Redei
import XuGraph.Chapter01.Tournaments

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y z : V}

namespace Chain

def MaximalLength (p : Chain R x y) := p.Simple ∧
  ∀ ⦃u v : V⦄ (q : Chain R u v), q.Simple → q.length ≤ p.length

theorem maximum [Fintype V] (ne : Nonempty V) (R : E → V → V → Prop) :
    ∃ x y, ∃ p : Chain R x y, p.MaximalLength := by
  classical
  let L := (range (Fintype.card V)).filter
    fun n => ∃ x y, ∃ p : Chain R x y, p.Simple ∧ p.length = n
  have mem {x y : V} (p : Chain R x y) (h : p.Simple) : p.length ∈ L := by
    have le := List.Nodup.length_le_card h
    rw [length_vertices] at le
    exact mem_filter.mpr ⟨mem_range.mpr le,x,y,p,h,rfl⟩
  obtain ⟨v⟩ := ne
  obtain ⟨n,hn,bound⟩ := L.exists_max_image id
    ⟨_,mem (.nil v) (List.nodup_singleton v)⟩
  obtain ⟨x,y,p,nd,eq⟩ := (mem_filter.mp hn).2
  exact ⟨x,y,p,nd,fun u v q hq => eq.symm ▸ (show q.length ≤ n from bound _ (mem q hq))⟩

theorem prev_mem (p : Chain R x y) (h : p.MaximalLength) {e : E} (a : R e z x) :
    z ∈ p.vertices := by
  by_contra nz
  have le := h.2 (.cons e a p) (List.nodup_cons.mpr ⟨nz,h.1⟩)
  exact Nat.not_succ_le_self p.length le

def snoc (p : Chain R x y) (e : E) (a : R e y z) : Chain R x z :=
  p.append (.cons e a (.nil _))

theorem snoc_vertices (p : Chain R x y) (e : E) (a : R e y z) :
    (p.snoc e a).vertices = p.vertices ++ [z] := by
  induction p with
  | nil => rfl
  | cons _ _ p ih => exact congrArg (List.cons _) (ih a)

theorem next_mem (p : Chain R x y) (h : p.MaximalLength) {e : E} (a : R e y z) :
    z ∈ p.vertices := by
  by_contra nz
  have nd : (p.snoc e a).Simple := by
    rw [Simple,snoc_vertices,List.nodup_append]
    exact ⟨h.1,List.nodup_singleton _,fun u h₁ v h₂ eq => nz ((eq.trans (List.mem_singleton.mp h₂)) ▸ h₁)⟩
  have le := h.2 (p.snoc e a) nd
  have eq := (p.snoc e a).length_vertices
  rw [snoc_vertices,List.length_append,p.length_vertices,List.length_singleton] at eq
  omega

theorem support_size [DecidableEq V] (p : Chain R x y) (nd : p.Simple) :
    p.vertices.toFinset.card = p.length + 1 :=
  (List.toFinset_card_of_nodup nd).trans p.length_vertices

end Chain

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem UGraph.long_path (G : UGraph V E) (h : G.Simple) :
    ∃ x y, ∃ p : G.Walk x y, p.Path ∧ p.Simple ∧ G.minDegree ≤ p.length := by
  classical
  obtain ⟨x,y,p,hm⟩ := Chain.maximum G.vertices (fun e a b => G.ends e = s(a,b))
  have hp := Chain.simple_path (ends := G.ends) (fun _ _ _ r => r) p hm.1
  refine ⟨x,y,p,hp,hm.1,?_⟩
  let H := G.toSimpleGraph h
  have sub : insert x (H.neighborFinset x) ⊆ p.vertices.toFinset := by
    intro v hv
    apply List.mem_toFinset.mpr
    rcases mem_insert.mp hv with rfl | a
    · exact p.start_mem
    obtain ⟨e,r⟩ := G.adj_symm ((H.mem_neighborFinset _ _).mp a)
    exact p.prev_mem hm r
  have le := card_le_card sub
  rw [p.support_size hm.1,card_insert_of_notMem (by simp),
    SimpleGraph.card_neighborFinset_eq_degree] at le
  have lo : G.minDegree ≤ G.degree x := inf'_le _ (mem_univ _)
  rw [G.simple_degree h] at lo
  exact lo.trans (Nat.le_of_succ_le_succ le)

theorem DGraph.long_path (D : DGraph V E) (h : D.Simple) :
    ∃ x y, ∃ p : D.DirectedWalk x y, p.Path ∧ p.Simple ∧ max D.minOut D.minIn ≤ p.length := by
  obtain ⟨x,y,p,hm⟩ := Chain.maximum D.vertices (fun e a b => D.ends e = (a,b))
  refine ⟨x,y,p,p.simple_path D.compatible hm.1,hm.1, max_le ?_ ?_⟩
  · have sub : {y} ∪ D.outNeighbors {y} ⊆ (p.vertices.toFinset : Set V) := by
      intro v hv
      apply List.mem_toFinset.mpr
      rcases hv with hv|⟨e,⟨a,_⟩,rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hv
        exact p.end_mem
      exact p.next_mem hm (e := e) (Prod.ext a rfl)
    have le := (D.out_neighbors_bound h _ (Set.singleton_nonempty _)).trans (Set.ncard_le_ncard sub)
    rwa [Set.ncard_coe_finset,p.support_size hm.1,Nat.add_le_add_iff_right] at le
  · have sub : {x} ∪ D.inNeighbors {x} ⊆ (p.vertices.toFinset : Set V) := by
      intro v hv
      apply List.mem_toFinset.mpr
      rcases hv with hv|⟨e,⟨_,a⟩,rfl⟩
      · obtain rfl := Set.mem_singleton_iff.mp hv
        exact p.start_mem
      exact p.prev_mem hm (e := e) (Prod.ext rfl a)
    have le := (D.in_neighbors_bound h _ (Set.singleton_nonempty _)).trans (Set.ncard_le_ncard sub)
    rwa [Set.ncard_coe_finset,p.support_size hm.1,Nat.add_le_add_iff_right] at le

end Xu
