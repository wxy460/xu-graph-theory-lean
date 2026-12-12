import XuGraph.Chapter03.Connectors

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E}

structure Cluster (G : UGraph V E) where
  carrier : Set V
  some : carrier.Nonempty
  conn : G.Joined carrier

namespace Cluster
variable {A B : G.Cluster}

def one (G : UGraph V E) (x : V) : G.Cluster :=
  ⟨{x},singleton_nonempty _,Joined.singleton G x⟩

def linked (A B : G.Cluster) := Disjoint A.carrier B.carrier ∧ G.AdjSets A.carrier B.carrier

theorem linked.symm (h : A.linked B) : B.linked A := ⟨h.1.symm,h.2.symm⟩

theorem linked_one {x y : V} (n : x ≠ y) (a : G.Adj x y) :
    (one G x).linked (one G y) :=
  ⟨disjoint_singleton_left.mpr n,adj_singletons a⟩

theorem five_aux (f : Fin 5 → G.Cluster)
    (m : Pairwise fun i j => (f i).linked (f j)) [Finite V] :
    (Grid.graph Grid.k5E).MinorOf G := by
  apply MinorModel.minor (B := fun i => (f i).carrier) _ Grid.k5_complete.1
  exact MinorModel.of_disjoint (fun i => (f i).some) (fun i => (f i).conn)
    (fun _ _ n => (m n).1) (fun h => (m (distinct_adj Grid.k5_complete.1 h)).2)

set_option maxHeartbeats 800000 in
theorem five [Finite V] {A B C D F : G.Cluster}
    (ab : A.linked B) (ac : A.linked C) (ad : A.linked D) (af : A.linked F)
    (bc : B.linked C) (bd : B.linked D) (bf : B.linked F)
    (cd : C.linked D) (cf : C.linked F) (df : D.linked F) :
    (Grid.graph Grid.k5E).MinorOf G := by
  apply five_aux ![A,B,C,D,F]
  intro i j n
  fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | assumption | apply linked.symm;assumption

theorem six_aux [Finite V] (L M : Fin 3 → G.Cluster)
    (d : Pairwise (fun i k => Disjoint (L i).carrier (L k).carrier))
    (e : Pairwise (fun i k => Disjoint (M i).carrier (M k).carrier))
    (l : ∀ i j, (L i).linked (M j)) :
    (biclique (Fin 3)).MinorOf G := by
  exact (MinorModel.biclique_model (L := fun i => (L i).carrier) (M := fun i => (M i).carrier)
    (fun i => (L i).some) (fun i => (M i).some) (fun i => (L i).conn) (fun i => (M i).conn)
    d e (fun i j => (l i j).1) (fun i j => (l i j).2)).minor (biclique_simple _)

theorem six [Finite V] {A B C X Y Z : G.Cluster}
    (ab : Disjoint A.carrier B.carrier) (ac : Disjoint A.carrier C.carrier)
    (bc : Disjoint B.carrier C.carrier) (xy : Disjoint X.carrier Y.carrier)
    (xz : Disjoint X.carrier Z.carrier) (yz : Disjoint Y.carrier Z.carrier)
    (ax : A.linked X) (ay : A.linked Y) (az : A.linked Z)
    (bx : B.linked X) (by' : B.linked Y) (bz : B.linked Z)
    (cx : C.linked X) (cy : C.linked Y) (cz : C.linked Z) :
    (biclique (Fin 3)).MinorOf G := by
  apply six_aux ![A,B,C] ![X,Y,Z]
  · intro i j n
    fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | assumption | apply Disjoint.symm;assumption
  · intro i j n
    fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | assumption | apply Disjoint.symm;assumption
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end Cluster
end Xu.UGraph
