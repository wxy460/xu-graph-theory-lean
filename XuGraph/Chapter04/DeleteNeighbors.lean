import XuGraph.Chapter04.SmallConnectivity
import XuGraph.Chapter03.ContractibleEdge

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {x y z : V} {A : Set V}

theorem Robust.smaller_side (r : G.Robust univ) (e : G.Adj x y)
    (s : A ⊆ away x y) (f : G.StableOn (away x y) (· ∈ A))
    (u : z ∈ A) (d : ¬G.Joined (away x z)) :
    ∃ B ⊂ A, B.Nonempty ∧ B ⊆ away x z ∧ G.StableOn (away x z) (· ∈ B) := by
  obtain ⟨P,g,⟨v,i,p⟩,⟨w,j,q⟩,c⟩ := (CliqueOn.pair e).side d
  let B := {b ∈ away x z | P b}
  have h (b : V) (l : b ∈ B) : b ∈ away x y :=
    ⟨l.1.1,fun m => c b l.1 l.2 (.inr m)⟩
  have m : G.StableOn (away x z) (· ∈ B) :=
    fun a k b l o => and_congr (iff_of_true k l) (g a k b l o)
  have step (a : V) (k : a ∈ B \ A) (b : V) (o : b ∈ univ \ {x}) (ad : G.Adj a b) :
      b ∈ B \ A := by
    have n : b ∉ A := fun l => k.2 ((f _ (h _ k.1) _ (s l) ad).mpr l)
    exact ⟨(m a k.1.1 b ⟨o.2,fun t => n (t.symm ▸ u)⟩ ad).mp k.1,n⟩
  have stable : G.StableOn (univ \ {x}) (· ∈ B \ A) :=
    fun a k b l ad => ⟨fun i => step a i b l ad,fun i => step b i a k (G.adj_symm ad)⟩
  refine ⟨B,⟨?_,fun sub => (sub u).1.2 rfl⟩,⟨v,i,p⟩,fun _ l => l.1,m⟩
  intro b l
  by_contra o
  have t := r.2.2 x _ stable b ⟨trivial,l.1.1⟩ w ⟨trivial,j.1⟩ ⟨l,o⟩
  exact q t.1.2

variable [Fintype V]

theorem away_nonempty (n : 3 ≤ Fintype.card V) (x y : V) : (away x y).Nonempty := by
  by_contra! m
  have s : univ ⊆ ({x,y} : Set V) := by
    intro v _
    by_contra k
    have e : v ∈ away x y := by rwa [away_compl]
    simp [m] at e
  have l := (ncard_le_ncard s).trans (ncard_insert_le _ _)
  rw [ncard_univ,Nat.card_eq_fintype_card,ncard_singleton] at l
  omega

theorem delete_neighbors (G : UGraph V E) (h : G.KConnected 2) (x : V) :
    ∃ y, x ≠ y ∧ G.Adj x y ∧ G.Joined (away x y) := by
  classical
  obtain ⟨n,g⟩ := G.two_connected.mp h
  have r := g.robust
  let D : Set (Set V) := {S | S.Nonempty ∧ ∃ y, x ≠ y ∧ G.Adj x y ∧
    S ⊆ away x y ∧ G.StableOn (away x y) (· ∈ S)}
  have start : D.Nonempty := by
    obtain ⟨y,xy,e⟩ := r.neighbor n x
    exact ⟨_,away_nonempty n x y,y,xy,e,Subset.rfl,fun _ h _ i _ => iff_of_true h i⟩
  obtain ⟨A,⟨⟨v,m⟩,y,xy,e,s,f⟩,minA⟩ := (Set.toFinite D).exists_minimal start
  obtain ⟨z,u,_,w,j,a,b⟩ := (r.2.2 y).exit (x := v) (y := x)
    ⟨trivial,(s m).2⟩ ⟨trivial,xy⟩ m (fun l => (s l).1 rfl)
  have eq : w = x := by_contra fun l => a ((f z (s u) w ⟨l,j.2⟩ b).mp u)
  subst w
  have xz := (s u).1.symm
  refine ⟨z,xz,G.adj_symm b,?_⟩
  by_contra d
  obtain ⟨B,i,t,k,p⟩ := r.smaller_side e s f u d
  exact i.2 (minA ⟨t,z,xz,G.adj_symm b,k,p⟩ i.1)

theorem connected_after_pair (G : UGraph V E) (h : G.KConnected 2) :
    ∃ x y, x ≠ y ∧ G.Adj x y ∧ ∃ a : (away x y).Nonempty,
      (G.restrict (Subgraph.induced G.Inc (away x y) a)).Connected := by
  obtain ⟨x⟩ := G.vertices
  obtain ⟨y,n,e,f⟩ := G.delete_neighbors h x
  have a := away_nonempty (G.two_connected.mp h).1 x y
  exact ⟨x,y,n,e,a,(G.joined_restrict _ a).mp f⟩

end Xu.UGraph
