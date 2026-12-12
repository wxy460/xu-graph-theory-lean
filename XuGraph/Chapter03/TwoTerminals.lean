import XuGraph.Chapter03.OuterBlocks
import XuGraph.Chapter03.SubcubicCriteria

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {S A B : Set V} {x y z : V}

def island (G : UGraph V E) (S : Set V) (x : V) :=
  {y ∈ S | ∀ P, G.StableOn S P → P x → P y}

theorem island_self (G : UGraph V E) (h : x ∈ S) : x ∈ G.island S x := ⟨h,fun _ _ k => k⟩

theorem island_step (m : y ∈ G.island S x) (n : z ∈ S) (a : G.Adj y z) : z ∈ G.island S x :=
  ⟨n,fun P f h => (f _ m.1 _ n a).mp (m.2 P f h)⟩

theorem island_stable (G : UGraph V E) (S : Set V) (x : V) : G.StableOn S (· ∈ G.island S x) :=
  fun _ h _ k a => ⟨fun m => island_step m k a,fun m => island_step m h (G.adj_symm a)⟩

theorem island_joined (G : UGraph V E) (m : x ∈ S) : G.Joined (G.island S x) := by
  intro P f u i v j p
  have ex (Q : V → Prop) (g : G.StableOn (G.island S x) Q) (w : V) (t : w ∈ G.island S x) :
      Q x → Q w := by
    intro b
    have l : G.StableOn S (fun r => r ∈ G.island S x ∧ Q r) := by
      intro a k b d e
      have z := G.island_stable S x a k b d e
      exact ⟨fun h => ⟨z.mp h.1,(g _ h.1 _ (z.mp h.1) e).mp h.2⟩,
        fun h => ⟨z.mpr h.1,(g _ (z.mpr h.1) _ h.1 e).mpr h.2⟩⟩
    exact (t.2 _ l ⟨G.island_self m,b⟩).2
  exact ex P f v j (by_contra fun n => ex (fun w => ¬ P w)
    (fun a l b k h => not_congr (f a l b k h)) u i n p)

theorem split_islands (h : ¬G.Joined S) :
    ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      G.Joined A ∧ G.Joined B ∧ G.StableOn S (· ∈ A) ∧ G.StableOn S (· ∈ B) := by
  unfold Joined at h
  push Not at h
  obtain ⟨P,f,a,i,b,j,l,k⟩ := h
  exact ⟨_,_,⟨a,G.island_self i⟩,⟨b,G.island_self j⟩,fun _ z => z.1,fun _ z => z.1,
    disjoint_left.mpr fun _ r s => s.2 (fun v => ¬P v)
      (fun u m v n d => not_congr (f u m v n d)) k (r.2 P f l),
    G.island_joined i,G.island_joined j,G.island_stable S a,G.island_stable S b⟩

theorem Joined.exit (h : G.Joined S) (i : x ∈ S) (j : y ∈ S) (m : x ∈ A) (n : y ∉ A) :
    ∃ a ∈ A, a ∈ S ∧ ∃ b ∈ S, b ∉ A ∧ G.Adj a b := by
  by_contra! k
  apply n (h (· ∈ A) _ _ i _ j m)
  intro a u b v e
  exact ⟨fun r => by_contra fun t => k a r u b v t e,
    fun r => by_contra fun t => k b r v a u t (G.adj_symm e)⟩

theorem Joined.neighbor (h : G.Joined S) (i : x ∈ S) (j : y ∈ S) (k : x ≠ y) :
    ∃ z ∈ S, z ≠ x ∧ G.Adj x z := by
  obtain ⟨_,rfl,_,z,m,n,t⟩ := h.exit (A := {x}) i j rfl k.symm
  exact ⟨z,m,n,t⟩

namespace Cluster
theorem two_three_aux [Finite V] (L : Fin 2 → G.Cluster) (M : Fin 3 → G.Cluster)
    (d : Pairwise fun i j => Disjoint (L i).carrier (L j).carrier)
    (e : Pairwise fun i j => Disjoint (M i).carrier (M j).carrier)
    (q : ∀ i j, (L i).linked (M j)) : KtwoThree.MinorOf G := by
  let f := Sum.elim L M
  apply MinorModel.minor (B := fun u => (f u).carrier) _ k23_simple
  apply MinorModel.of_disjoint (fun i => (f i).some) (fun i => (f i).conn)
  · rintro (i|i) (j|j) h
    · exact d (fun l => h (congrArg Sum.inl l))
    · exact (q i j).1
    · exact (q j i).1.symm
    exact e (fun l => h (congrArg Sum.inr l))
  rintro r t ⟨⟨u,v⟩,h⟩
  rcases Sym2.eq_iff.mp (show s(Sum.inl u,Sum.inr v) = s(r,t) from h) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (q u v).2
  exact (q u v).2.symm

theorem two_three [Finite V] {A B X Y Z : G.Cluster}
    (ab : Disjoint A.carrier B.carrier) (xy : Disjoint X.carrier Y.carrier)
    (xz : Disjoint X.carrier Z.carrier) (yz : Disjoint Y.carrier Z.carrier)
    (ax : A.linked X) (ay : A.linked Y) (az : A.linked Z)
    (bx : B.linked X) (by' : B.linked Y) (bz : B.linked Z) : KtwoThree.MinorOf G := by
  apply two_three_aux ![A,B] ![X,Y,Z]
  · intro i j n
    fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | assumption | apply Disjoint.symm;assumption
  · intro i j n
    fin_cases i <;> fin_cases j <;> first | exact (n rfl).elim | assumption | apply Disjoint.symm;assumption
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end Cluster

def aside (x y z : V) := {w | w ≠ x ∧ w ≠ y ∧ w ≠ z}

theorem Robust.attaches (h : G.Robust univ) (n : y ≠ z)
    (f : ∀ v ∈ aside x y z, ¬G.Adj x v) (u : A.Nonempty) (b : A ⊆ aside x y z)
    (c : G.StableOn (aside x y z) (· ∈ A)) : G.AdjSets {y} A ∧ G.AdjSets {z} A := by
  obtain ⟨v,t⟩ := u
  have l (a : V) (s : a ∈ A) (w : V) (j : w ∉ A) (k : G.Adj a w) : w = y ∨ w = z := by
    by_contra! m
    have p : w ≠ x := by rintro rfl;exact f a (b s) (G.adj_symm k)
    exact j ((c _ (b s) _ ⟨p,m⟩ k).mp s)
  obtain ⟨a,i,_,w,m,j,k⟩ := (h.2.2 z).exit (x := v) (y := y) ⟨trivial,(b t).2.2⟩
    ⟨trivial,n⟩ t (fun e => (b e).2.1 rfl)
  obtain rfl := (l a i w j k).resolve_right m.2
  obtain ⟨a',i',_,w',m',j',k'⟩ := (h.2.2 w).exit (x := v) (y := z) ⟨trivial,(b t).2.1⟩
    ⟨trivial,n.symm⟩ t (fun e => (b e).2.2 rfl)
  obtain rfl := (l a' i' w' j' k').resolve_left m'.2
  exact ⟨⟨_,rfl,_,i,G.adj_symm k⟩,⟨_,rfl,_,i',G.adj_symm k'⟩⟩

theorem NoOuterMinor.remaining [Finite V] (g : G.NoOuterMinor) (h : G.Robust univ)
    (s : G.Simple) (n : y ≠ z) (a : G.Adj x y) (b : G.Adj x z)
    (f : ∀ v, G.Adj x v → v = y ∨ v = z) : G.Joined (aside x y z) := by
  by_contra q
  obtain ⟨A,B,u,v,d,e,l,j,k,r,t⟩ := split_islands q
  have m : ∀ w ∈ aside x y z, ¬G.Adj x w :=
    fun w p i => (f w i).elim p.2.1 p.2.2
  obtain ⟨ya,za⟩ := h.attaches n m u d r
  obtain ⟨yb,zb⟩ := h.attaches n m v e t
  apply g.2
  apply Cluster.two_three (A := Cluster.one G y) (B := Cluster.one G z)
    (X := Cluster.one G x) (Y := ⟨A,u,j⟩) (Z := ⟨B,v,k⟩)
  · exact disjoint_singleton_left.mpr n
  · exact disjoint_singleton_left.mpr (fun p => (d p).1 rfl)
  · exact disjoint_singleton_left.mpr (fun p => (e p).1 rfl)
  · exact l
  · exact Cluster.linked_one (distinct_adj s a).symm (G.adj_symm a)
  · exact ⟨disjoint_singleton_left.mpr (fun p => (d p).2.1 rfl),ya⟩
  · exact ⟨disjoint_singleton_left.mpr (fun p => (e p).2.1 rfl),yb⟩
  · exact Cluster.linked_one (distinct_adj s b).symm (G.adj_symm b)
  · exact ⟨disjoint_singleton_left.mpr (fun p => (d p).2.2 rfl),za⟩
  exact ⟨disjoint_singleton_left.mpr (fun p => (e p).2.2 rfl),zb⟩

end Xu.UGraph
