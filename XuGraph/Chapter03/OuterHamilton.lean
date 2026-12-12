import XuGraph.Chapter03.BoundaryOfBlock
import XuGraph.Chapter03.NeighborCycles
import XuGraph.Chapter01.HamiltonEdge

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F}

theorem Robust.mono_adj (h : G.Robust univ) (j : ∀ u v, u ≠ v → G.Adj u v → H.Adj u v) :
    H.Robust univ := by
  have a {S : Set V} (t : G.Joined S) : H.Joined S := by
    intro P s
    apply t P
    intro u m v n q
    by_cases d : u = v
    · rw [d]
    exact s _ m _ n (j _ _ d q)
  exact ⟨h.1,a h.2.1,fun x => a (h.2.2 x)⟩

theorem Block.robust [Finite V] (b : G.Block) : G.Robust univ := by
  refine ⟨⟨G.vertices.some,trivial⟩,G.joined_of_reach id G.Adj (fun _ => trivial)
    (fun x _ => ⟨x,rfl⟩) (fun _ _ e => e) b.1,?_⟩
  intro x
  exact G.joined_of_reach (fun u : {v // v ≠ x} => u.val) (fun u v => G.Adj u.val v.val)
    (fun u => ⟨trivial,u.property⟩) (fun y m => ⟨⟨y,m.2⟩,rfl⟩) (fun _ _ a => a)
    ((G.after_all b.1 x).mp (b.2 x))

theorem Robust.block [Finite V] (b : G.Robust univ) : G.Block := by
  have t : G.Connected := G.reach_of_joined (S := univ) id G.Adj (fun _ => trivial) (fun x _ => ⟨x,rfl⟩)
    Function.injective_id (fun _ _ a => a) b.2.1
  exact ⟨t,fun x => (G.after_all t x).mpr
    (G.reach_of_joined (S := univ \ {x}) (fun u : {v // v ≠ x} => u.val) (fun u v => G.Adj u.val v.val)
      (fun u => ⟨trivial,u.property⟩) (fun y m => ⟨⟨y,m.2⟩,rfl⟩) Subtype.val_injective
      (fun _ _ a => a) (b.2.2 x))⟩

variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem Robust.neighbor (h : G.Robust univ) (n : 3 ≤ G.order) (x : V) :
    ∃ y, x ≠ y ∧ G.Adj x y := by
  letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < G.order by omega)
  obtain ⟨y,k⟩ := exists_ne x
  obtain ⟨z,_,d,r⟩ := h.2.1.neighbor (x := x) (y := y) trivial trivial k.symm
  exact ⟨z,d.symm,r⟩

namespace Representation
variable (R : G.PlaneGraph)

theorem robust_faces (s : G.Simple) (n : 3 ≤ G.order) (h : G.Robust univ) : 2 ≤ R.faceCount := by
  obtain ⟨_,_,e,_⟩ := h.neighbor n G.vertices.some
  obtain ⟨_,t,_⟩ := h.incident_cycle s n e
  exact R.contains_cycle t

theorem enclosing_cycle (s : G.Simple) (n : 3 ≤ G.order) (h : G.Robust univ)
    (U : R.Face) (m : ∀ v, R.touches U v) :
    G.HamiltonEdges (R.boundary U).toFinset := by
  have t := R.block_boundary_cycle s.1 h (R.robust_faces s n h) U
  refine ⟨t,?_⟩
  obtain ⟨x,p,c,f⟩ := t
  have ham : p.HamiltonCycle := by
    refine ⟨c,fun v => ?_⟩
    obtain ⟨y,d,a⟩ := h.neighbor n v
    obtain ⟨e,j,i⟩ := R.edge_at_touch (m v) d a
    exact p.vertex_of_edge (ends := G.ends) (fun _ _ _ k => k)
      ((f _).mp (Set.mem_toFinset.mpr j)) i
  have b : (R.boundary U).toFinset = p.edges.toFinset := by ext i; rw [List.mem_toFinset,f]
  rw [b,List.toFinset_card_of_nodup c.2.2]
  exact ham.length_eq

end Representation

theorem Outerplanar.hamilton_simple (p : G.Outerplanar) (s : G.Simple) (n : 3 ≤ G.order)
    (h : G.Robust univ) : G.Hamiltonian := by
  obtain ⟨R,U,_,m⟩ := p
  exact hamilton_edges_iff.mpr ⟨_,R.enclosing_cycle s n h U m⟩

theorem Outerplanar.hamilton_iff (p : G.Outerplanar) (n : 3 ≤ G.order) :
    G.Hamiltonian ↔ G.Block := by
  refine ⟨fun a => ⟨G.hamilton_connected a,G.hamilton_no_cut a⟩,fun b => ?_⟩
  letI := Fintype.ofFinite {u : Sym2 V // u ∈ range G.ends ∧ ¬u.IsDiag}
  have q := p.minor G.simpleCore_minor G.simpleCore_simple
  have t : G.simpleCore.Robust univ :=
    b.robust.mono_adj (fun u v d j => (G.simpleCore_adj _ _).mpr ⟨j,d⟩)
  exact G.simpleCore.transfer_hamilton n (fun u v d => ((G.simpleCore_adj _ _).mp d).1)
    (q.hamilton_simple G.simpleCore_simple n t)

end Xu.UGraph
