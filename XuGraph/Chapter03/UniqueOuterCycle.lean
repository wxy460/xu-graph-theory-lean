import XuGraph.Chapter03.HamiltonSides

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E F : Type*} {G : UGraph V E} {H : UGraph V F} {x y : V} {A B : Set V}

namespace Cluster

theorem four_aux [Finite V] (f : Fin 4 → G.Cluster)
    (h : Pairwise fun i j => (f i).linked (f j)) : Kfour.MinorOf G :=
  (MinorModel.of_disjoint (B := fun i => (f i).carrier)
    (fun i => (f i).some) (fun i => (f i).conn) (fun _ _ n => (h n).1)
    (fun q => (h (distinct_adj Grid.k4_complete.1 q)).2)).minor Grid.k4_complete.1

theorem four [Finite V] {A B C D : G.Cluster} (ab : A.linked B) (ac : A.linked C)
    (ad : A.linked D) (bc : B.linked C) (bd : B.linked D) (cd : C.linked D) :
    Kfour.MinorOf G := by
  apply four_aux ![A,B,C,D]
  intro i j n
  fin_cases i <;> fin_cases j <;>
    first | exact (n rfl).elim | assumption | apply linked.symm;assumption

end Cluster

theorem Joined.link (h : G.Joined (A ∪ B)) (a : A.Nonempty) (b : B.Nonempty)
    (d : Disjoint A B) : G.AdjSets A B := by
  obtain ⟨u,m⟩ := a
  obtain ⟨v,i⟩ := b
  obtain ⟨r,k,_,w,j,p,l⟩ := h.exit (x := u) (y := v) (.inl m) (.inr i) m
    (disjoint_right.mp d i)
  exact ⟨_,k,w,j.resolve_left p,l⟩

theorem NoOuterMinor.not_chord [Finite V] (g : G.NoOuterMinor) (n : x ≠ y)
    (m : G.Adj x y) (t : G.Joined ({x,y} : Set V)ᶜ)
    (a : G.Middle x y A) (b : G.Middle x y B) (d : Disjoint A B)
    (r : A ∪ B = ({x,y} : Set V)ᶜ) : False := by
  rw [← r] at t
  obtain ⟨u,p,q,j,l,f⟩ := a
  obtain ⟨v,w,k,i,o,e⟩ := b
  exact g.1 (Cluster.four (C := ⟨A,u,j⟩) (D := ⟨B,v,i⟩) (Cluster.linked_one n m)
    ⟨disjoint_singleton_left.mpr p,l⟩ ⟨disjoint_singleton_left.mpr w,o⟩
    ⟨disjoint_singleton_left.mpr q,f⟩ ⟨disjoint_singleton_left.mpr k,e⟩ ⟨d,t.link u v d⟩)

variable [Fintype V] [Fintype E]

theorem Outerplanar.required_edge (p : G.Outerplanar) (n : x ≠ y) (m : G.Adj x y)
    (t : G.Joined ({x,y} : Set V)ᶜ) (h : H.Hamiltonian)
    (l : ∀ u v, H.Adj u v → G.Adj u v) : H.Adj x y := by
  by_contra b
  obtain ⟨A,B,a,c,d,r⟩ := hamilton_split h n b
  exact p.no_outer_minor.not_chord n m t (a.mono l) (c.mono l) d r

theorem Outerplanar.hamilton_mem (p : G.Outerplanar) (s : G.Simple)
    {C : Finset E} (h : G.HamiltonEdges C) {e : E} (m : G.ends e = s(x,y)) :
    e ∈ C ↔ G.Joined ({x,y} : Set V)ᶜ := by
  have n := distinct_adj s ⟨e,m⟩
  refine ⟨fun a => h.joined_off a m n,fun t => ?_⟩
  obtain ⟨f,b⟩ := p.required_edge n ⟨e,m⟩ t h.spans (fun _ _ ⟨f,k⟩ => ⟨f.val,k⟩)
  exact (s.2 ((show G.ends f.val = s(x,y) from b).trans m.symm)) ▸ f.property

theorem Outerplanar.hamilton_unique (p : G.Outerplanar) (s : G.Simple)
    {C D : Finset E} (h : G.HamiltonEdges C) (k : G.HamiltonEdges D) : C = D := by
  ext e
  rw [p.hamilton_mem s h (G.at_pair e).symm,p.hamilton_mem s k (G.at_pair e).symm]

theorem Representation.outer_boundary_unique (R : G.PlaneGraph) (s : G.Simple)
    (n : 3 ≤ G.order) (h : G.Block) (U : R.Face) (m : ∀ v, R.touches U v) :
    ∀ C, G.HamiltonEdges C ↔ C = (R.boundary U).toFinset := by
  have t := R.enclosing_cycle s n h.robust U m
  exact fun _ => ⟨fun b => (outer_of_face U m).hamilton_unique s b t,fun e => e.symm ▸ t⟩

end Xu.UGraph
