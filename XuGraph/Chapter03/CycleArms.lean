import XuGraph.Chapter03.HamiltonSides
import XuGraph.Chapter03.PairPasting

namespace Xu.UGraph
open Set
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {x y : V}
  {C : Finset E} {A B : Set V}

theorem cycle_at_vertex (c : Chain.CycleEdges G.step C) (u : ∃ e ∈ C, G.Inc e x)
    (v : ∃ e ∈ C, G.Inc e y) :
    ∃ p : (G.onEdges C).Walk x x, p.vertices.tail.Nodup ∧ y ∈ p.vertices := by
  obtain ⟨z,p,h,k⟩ := c
  obtain ⟨q,m,_⟩ := G.restrict_edges p fun e i => (k e).mpr i
  obtain ⟨e,i,t⟩ := u
  obtain ⟨f,j,r⟩ := v
  have a : x ∈ q.vertices := by
    rw [m]; exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ s => s) ((k e).mp i) t
  have b : y ∈ q.vertices := by
    rw [m]; exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ s => s) ((k f).mp j) r
  have l : q.vertices.tail.Nodup := by rw [m]; exact h.2.1
  obtain ⟨s,t,d⟩ := q.split_vertex a
  rw [d,Chain.tail_append] at l
  rw [d,Chain.mem_append] at b
  exact ⟨t.append s,by rw [Chain.tail_append,List.nodup_append_comm];exact l,
    by rw [Chain.mem_append];exact b.symm⟩

theorem cycle_middle (c : Chain.CycleEdges G.step C) (u : ∃ e ∈ C, G.Inc e x)
    (v : ∃ e ∈ C, G.Inc e y) (n : x ≠ y) (m : ¬(G.onEdges C).Adj x y) :
    ∃ A B, (G.onEdges C).Middle x y A ∧ (G.onEdges C).Middle x y B ∧ Disjoint A B := by
  obtain ⟨p,f,o⟩ := cycle_at_vertex c u v
  obtain ⟨l,r,eq⟩ := p.split_vertex o
  have left : 0 < l.length := Nat.pos_of_ne_zero fun z => n (l.zero_endpoints z)
  have right : 0 < r.length := Nat.pos_of_ne_zero fun z => n (r.zero_endpoints z).symm
  rw [eq,Chain.tail_append,List.nodup_append] at f
  have ls : l.Simple := by
    rw [Chain.Simple,l.first_tail,List.nodup_cons]
    refine ⟨fun v => f.2.2 _ v _ ?_ rfl,f.1⟩
    rw [r.last_of_tail right]
    exact List.mem_append_right _ List.mem_cons_self
  have rs : r.Simple := by
    rw [Chain.Simple,r.first_tail,List.nodup_cons]
    refine ⟨fun v => f.2.2 _ ?_ _ v rfl,f.2.1⟩
    rw [l.last_of_tail left]
    exact List.mem_append_right _ List.mem_cons_self
  refine ⟨_,_,middle_of_path n m l ls,
    (middle_of_path n.symm (fun d => m ((G.onEdges C).adj_symm d)) r rs).swap,disjoint_left.mpr ?_⟩
  intro v i j
  exact f.2.2 _ (List.dropLast_subset _ i) _ (List.dropLast_subset _ j) rfl

theorem Middle.image (a : G.Middle x y A) (φ : V ↪ W) (h : ∀ i j, G.Adj i j → H.Adj (φ i) (φ j)) :
    H.Middle (φ x) (φ y) (φ '' A) := by
  obtain ⟨m,k,l,c,⟨_,rfl,u,i,d⟩,_,rfl,w,j,e⟩ := a
  exact ⟨m.image _,fun ⟨_,d,m⟩ => k (φ.injective m ▸ d),
    fun ⟨_,d,m⟩ => l (φ.injective m ▸ d),
    c.image (fun _ _ a => .inr (h _ _ a)),⟨_,rfl,φ u,mem_image_of_mem _ i,h _ _ d⟩,
    _,rfl,φ w,mem_image_of_mem _ j,h _ _ e⟩

theorem NoWagner.cross [Finite V] {a b : V} (n : G.NoWagner) (p : x ≠ y) (q : G.Adj x y)
    (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) (ab : a ≠ b)
    (e : G.Adj y a) (f : G.Adj y b) (s : G.Middle a b A) (t : G.Middle a b B)
    (d : Disjoint A B) (u : x ∉ A) (v : y ∉ A) (w : x ∉ B) (z : y ∉ B) :
    ¬G.AdjSets {x} A ∨ ¬G.AdjSets {x} B := by
  by_contra! k
  apply n.2
  apply Cluster.six (A := Cluster.one G y) (B := ⟨A,s.1,s.2.2.2.1⟩) (C := ⟨B,t.1,t.2.2.2.1⟩)
    (X := Cluster.one G x) (Y := Cluster.one G a) (Z := Cluster.one G b)
  · exact disjoint_singleton_left.mpr v
  · exact disjoint_singleton_left.mpr z
  · exact d
  · exact disjoint_singleton_left.mpr ax.symm
  · exact disjoint_singleton_left.mpr bx.symm
  · exact disjoint_singleton_left.mpr ab
  · exact Cluster.linked_one p.symm (G.adj_symm q)
  · exact Cluster.linked_one ay.symm e
  · exact Cluster.linked_one by'.symm f
  · exact ⟨disjoint_singleton_right.mpr u,k.1.symm⟩
  · exact ⟨disjoint_singleton_right.mpr s.2.1,s.2.2.2.2.1.symm⟩
  · exact ⟨disjoint_singleton_right.mpr s.2.2.1,s.2.2.2.2.2.symm⟩
  · exact ⟨disjoint_singleton_right.mpr w,k.2.symm⟩
  · exact ⟨disjoint_singleton_right.mpr t.2.1,t.2.2.2.2.1.symm⟩
  exact ⟨disjoint_singleton_right.mpr t.2.2.1,t.2.2.2.2.2.symm⟩

end Xu.UGraph
