import XuGraph.Chapter03.ConeSeparation
import XuGraph.Chapter01.Rotation

namespace Xu.UGraph
open Set
variable {V E : Type*} {G : UGraph V E} {x y : V} {S : Set V}

theorem NoWagner.two_low [Finite V] (n : G.NoWagner) (s : G.Simple) (m : x ∉ S)
    (all : ∀ v ∈ S, G.Adj x v) (size : 4 ≤ S.ncard) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬G.Adj a b ∧
      {v ∈ S | G.Adj a v}.ncard ≤ 2 ∧ {v ∈ S | G.Adj b v}.ncard ≤ 2 := by
  let C := {a ∈ S | {v ∈ S | G.Adj a v}.ncard ≤ 2}
  by_contra f
  have k : G.CliqueOn C := fun a u b v d =>
    by_contra fun t => f ⟨a,u.1,b,v.1,d,t,u.2,v.2⟩
  have t : S ⊆ C := by
    intro z m'
    by_contra q
    obtain ⟨a,⟨i,j⟩,b⟩ := n.low_outside s m all k ⟨z,m',q⟩
    exact j ⟨i,b⟩
  obtain ⟨a,u⟩ := (ncard_pos (s := S)).mp (by omega)
  have sub : S \ {a} ⊆ {v ∈ S | G.Adj a v} := fun v g =>
    ⟨g.1,k a (t u) v (t g.1) (Ne.symm g.2)⟩
  have h := (ncard_le_ncard sub).trans (t u).2
  rw [ncard_diff_singleton_of_mem u] at h
  omega

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem neighbor_count (s : G.Simple) (x : V) : {v | G.Adj x v}.ncard = G.degree x := by
  classical
  have k : {v | G.Adj x v} = (G.lastSet x : Set V) := by ext; simp [lastSet]
  rw [k,ncard_coe_finset,G.lastSet_card s]

theorem degree_universal (s : G.Simple) (x : V) :
    G.degree x = G.order - 1 ↔ ∀ v, v ≠ x → G.Adj x v := by
  have sub : {v | G.Adj x v} ⊆ univ \ {x} :=
    fun _ h => ⟨mem_univ _,(distinct_adj s h).symm⟩
  have k : (univ \ {x} : Set V).ncard = G.order - 1 := by
    rw [ncard_diff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_eq_fintype_card];rfl
  rw [← neighbor_count s,← k]
  constructor
  · intro h v n
    change v ∈ {w | G.Adj x w}
    exact (eq_of_subset_of_ncard_le sub h.ge).symm ▸
      (show v ∈ univ \ {x} from ⟨mem_univ _,n⟩)
  intro a
  rw [Subset.antisymm sub (fun v h => a v h.2)]

theorem Planar.two_nonadjacent (p : G.Planar) (s : G.Simple) (n : 5 ≤ G.order)
    (d : G.maxDegree = G.order - 1) :
    ∃ a b : V, a ≠ b ∧ ¬G.Adj a b ∧ G.degree a ≤ 3 ∧ G.degree b ≤ 3 := by
  letI := G.vertices
  obtain ⟨z,_,k⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty G.degree
  have t := (degree_universal s z).mp (k.symm.trans d)
  let S := (univ \ {z} : Set V)
  have m : 4 ≤ S.ncard := by
    dsimp only [S]
    rw [ncard_diff_singleton_of_mem (mem_univ _),ncard_univ,Nat.card_eq_fintype_card]
    unfold order at n;omega
  obtain ⟨a,i,b,j,f,l,u,v⟩ := p.no_wagner.two_low s (S := S) (x := z)
    (fun h => h.2 rfl) (fun w h => t w h.2) m
  have bnd (w : V) (r : w ∈ S) (g : {q ∈ S | G.Adj w q}.ncard ≤ 2) : G.degree w ≤ 3 := by
    have e : {q ∈ S | G.Adj w q} = {q | G.Adj w q} \ {z} := by
      ext q; simp [S,and_comm]
    rw [e,ncard_diff_singleton_of_mem (show z ∈ {q | G.Adj w q} from G.adj_symm (t w r.2)),
      neighbor_count s] at g
    omega
  exact ⟨a,b,f,l,bnd a i u,bnd b j v⟩

end Xu.UGraph
