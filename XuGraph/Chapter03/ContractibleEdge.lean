import XuGraph.Chapter03.ChartrandHarary
import XuGraph.Chapter03.ConeSeparation
import XuGraph.Chapter03.OuterHamilton

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {A : Set V} {x y z a b : V}

def away (x y : V) := {v | v ≠ x ∧ v ≠ y}

theorem away_compl (x y : V) : away x y = ({x,y} : Set V)ᶜ := by
  ext
  simp [away]

variable [Fintype V]

theorem ThreeConnected.away (t : G.ThreeConnected) (x y : V) :
    G.Joined (UGraph.away x y) := by rw [away_compl];exact t.2.2.2 x y

theorem ThreeConnected.away_nonempty (t : G.ThreeConnected) (x y : V) :
    (UGraph.away x y).Nonempty := by
  by_contra! n
  have m : univ ⊆ ({x,y} : Set V) := by
    intro v _
    by_contra h
    have q : v ∈ UGraph.away x y := by rwa [away_compl]
    simp [n] at q
  have l := (ncard_le_ncard m).trans (ncard_insert_le _ _)
  rw [ncard_univ,Nat.card_eq_fintype_card,ncard_singleton] at l
  have j := t.1
  unfold order at j
  omega

theorem ThreeConnected.shrink_side (t : G.ThreeConnected) (e : G.Adj x y)
    (s : A ⊆ aside x y z) (f : G.StableOn (aside x y z) (· ∈ A))
    (u : a ∈ A) (d : ¬G.Joined (aside z a b)) :
    ∃ B ⊂ A, B.Nonempty ∧ B ⊆ aside z a b ∧ G.StableOn (aside z a b) (· ∈ B) := by
  obtain ⟨P,g,⟨v,i,p⟩,⟨w,j,q⟩,c⟩ := (CliqueOn.pair e).side d
  let B := {r ∈ aside z a b | P r}
  have h (r : V) (l : r ∈ B) : r ∈ aside x y z :=
    ⟨fun k => c r l.1 l.2 (.inl k),fun k => c r l.1 l.2 (.inr k),l.1.1⟩
  have m : G.StableOn (aside z a b) (· ∈ B) :=
    fun r k r' k' l => and_congr (iff_of_true k k') (g r k r' k' l)
  have step (r : V) (k : r ∈ B \ A) (l : V) (o : l ∈ UGraph.away z b) (adj : G.Adj r l) :
      l ∈ B \ A := by
    have n : l ∉ A := fun a' => k.2 ((f _ (h r k.1) _ (s a') adj).mpr a')
    exact ⟨(m r k.1.1 l ⟨o.1,fun p => n (p.symm ▸ u),o.2⟩ adj).mp k.1,n⟩
  have stable : G.StableOn (UGraph.away z b) (· ∈ B \ A) :=
    fun r k l o adj => ⟨fun a' => step r a' l o adj,fun a' => step l a' r k (G.adj_symm adj)⟩
  refine ⟨B,⟨?_,fun r => (r u).1.2.1 rfl⟩,⟨v,i,p⟩,fun _ l => l.1,m⟩
  intro r l
  by_contra o
  have k := t.away z b _ stable r ⟨l.1.1,l.1.2.2⟩ w ⟨j.1,j.2.2⟩ ⟨l,o⟩
  exact q k.1.2

theorem ThreeConnected.contractible (t : G.ThreeConnected) :
    ∃ x y, x ≠ y ∧ G.Adj x y ∧ G.Robust (UGraph.away x y) := by
  classical
  have r : G.Robust univ := by
    refine ⟨⟨G.vertices.some,trivial⟩,G.joined_of_reach id G.Adj (fun _ => trivial)
      (fun x _ => ⟨x,rfl⟩) (fun _ _ e => e) t.2.1,fun x => ?_⟩
    rw [show univ \ {x} = ({x} : Set V)ᶜ by ext;simp]
    exact t.2.2.1 x
  let D : Set (Set V) := {S | S.Nonempty ∧ ∃ u v w, u ≠ v ∧ G.Adj u v ∧ w ∈ UGraph.away u v ∧
    S ⊆ aside u v w ∧ G.StableOn (aside u v w) (· ∈ S)}
  have start : D.Nonempty := by
    let x := G.vertices.some
    obtain ⟨y,xy,e⟩ := r.neighbor (le_trans (by decide) t.1) x
    obtain ⟨z,l⟩ := t.away_nonempty x y
    have n : (aside x y z).Nonempty := by
      by_contra! b
      have q : univ ⊆ ({x,y,z} : Set V) := by
        intro a _
        by_contra! h
        have f : a ∈ aside x y z := by simpa [aside] using h
        simp [b] at f
      have k := (ncard_le_ncard q).trans (ncard_insert_le _ _)
      rw [ncard_univ,Nat.card_eq_fintype_card,ncard_pair l.2.symm] at k
      have g := t.1
      unfold order at g
      omega
    exact ⟨_,n,x,y,z,xy,e,l,Subset.rfl,fun _ h _ i _ => iff_of_true h i⟩
  obtain ⟨A,⟨⟨v,h⟩,x,y,z,_,e,l,s,f⟩,minA⟩ := (Set.toFinite D).exists_minimal start
  have k := s h
  obtain ⟨a,u,_,w,j,g,m⟩ := (t.away x y).exit (x := v) (y := z) ⟨k.1,k.2.1⟩ l h
    (fun a => (s a).2.2 rfl)
  have eq : w = z := by_contra fun i => g ((f a (s u) w ⟨j.1,j.2,i⟩ m).mp u)
  subst w
  have az := (s u).2.2
  refine ⟨z,a,az.symm,G.adj_symm m,t.away_nonempty z a,t.away z a,fun b => ?_⟩
  rw [show UGraph.away z a \ {b} = aside z a b by ext; simp [UGraph.away,aside,and_assoc]]
  by_contra d
  obtain ⟨B,i,n,k,p⟩ := t.shrink_side e s f u d
  by_cases yb : b = z
  · subst b
    exact d (by simpa [aside,UGraph.away,and_assoc,and_left_comm,and_comm] using t.away z a)
  by_cases ba : b = a
  · subst b
    exact d (by simpa [aside,UGraph.away] using t.away z a)
  exact i.2 (minA ⟨n,z,a,b,az.symm,G.adj_symm m,⟨yb,ba⟩,k,p⟩ i.1)

end Xu.UGraph
