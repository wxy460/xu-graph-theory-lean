import XuGraph.Chapter01.TrailSplit
import XuGraph.Chapter01.AlmostBalanced
import XuGraph.Chapter01.EulerNetworks

namespace Xu
open Finset
variable {V E : Type*} [Fintype E] [DecidableEq V] [Fintype V] {k : ℕ}

namespace DGraph
variable (D : DGraph V E)

def imbalance (x : V) := (D.outDegree x - D.inDegree x) + (D.inDegree x - D.outDegree x)

theorem imbalance_sums (h : ∑ x, D.imbalance x = 2*k) :
    (∑ x, (D.outDegree x - D.inDegree x)) = k ∧
    (∑ x, (D.inDegree x - D.outDegree x)) = k := by
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl fun x _ =>
    show D.outDegree x + (D.inDegree x - D.outDegree x) =
      D.inDegree x + (D.outDegree x - D.inDegree x) from by omega
  rw [sum_add_distrib,sum_add_distrib,D.degree_sums.1,D.degree_sums.2] at e
  unfold imbalance at h
  rw [sum_add_distrib] at h
  omega

theorem assign_slots (f : V → ℕ) (h : ∑ x, f x = k) :
    ∃ g : Fin k → V, (∀ i, 0 < f (g i)) ∧
      ∀ x, (∑ i, if g i = x then 1 else 0 : ℕ) = f x := by
  have card : Fintype.card (Fin k) = Fintype.card (Σ x, Fin (f x)) := by
    simp [Fintype.card_sigma,h]
  let e := Fintype.equivOfCardEq card
  refine ⟨fun i => (e i).1,fun i => Nat.zero_lt_of_lt (e i).2.isLt,?_⟩
  intro x
  rw [Fintype.sum_equiv e _ (fun p => if p.1 = x then 1 else 0) (fun _ => rfl),
    Fintype.sum_sigma,sum_eq_single_of_mem x (mem_univ _)]
  · simp
  intro y _ ne
  simp [ne]

theorem balance_by_arcs (c : D.Connected) (h : ∑ x, D.imbalance x = 2*k) :
    ∃ A : DGraph V (E ⊕ Fin k), A.Eulerian ∧ (∀ e, A.ends (.inl e) = D.ends e) ∧
      (∀ i, D.outDegree (A.tail (.inr i)) < D.inDegree (A.tail (.inr i)) ∧
        D.inDegree (A.head (.inr i)) < D.outDegree (A.head (.inr i))) := by
  obtain ⟨p,q⟩ := D.imbalance_sums h
  obtain ⟨a,ha,na⟩ := assign_slots _ q
  obtain ⟨b,hb,nb⟩ := assign_slots _ p
  let A : DGraph V (E ⊕ Fin k) := ⟨D.vertices,Sum.elim D.ends (fun i => (a i,b i))⟩
  refine ⟨A,A.euler_iff.mpr ⟨?_,?_⟩,fun _ => rfl,
    fun i => ⟨Nat.lt_of_sub_pos (ha i),Nat.lt_of_sub_pos (hb i)⟩⟩
  · intro u v
    refine Relation.ReflTransGen.mono ?_ (c u v)
    rintro x y (⟨e,h⟩|⟨e,h⟩)
    · exact .inl ⟨.inl e,h⟩
    exact .inr ⟨.inl e,h⟩
  intro x
  rw [BalancedAt,outDegree,inDegree,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change D.outDegree x + (∑ i, if a i = x then 1 else 0) =
    D.inDegree x + (∑ i, if b i = x then 1 else 0)
  rw [na,nb]
  omega

theorem directed_trail_partition (c : D.Connected) (pos : 0 < k)
    (h : ∑ x, D.imbalance x = 2*k) :
    Chain.TrailPartition D.step (fun x => D.inDegree x < D.outDegree x)
      (fun y => D.outDegree y < D.inDegree y) k := by
  obtain ⟨A,ha,l,r⟩ := D.balance_by_arcs c h
  refine Fintype.card_fin k ▸ Chain.partition_by_markers (S := A.step) (⟨0,pos⟩ : Fin k)
    ?_ ?_ (fun _ a b => (Nat.lt_asymm a b)) ha
  · intro e a b step
    exact (l e).symm.trans step
  intro i a b step
  have eq : A.ends (.inr i) = (a,b) := step
  have m := r i
  rw [tail,head,eq] at m
  exact m

end DGraph

namespace UGraph
variable (G : UGraph V E)

theorem oriented_imbalance {D : DGraph V E} (o : G.IsOrientation D) (h : D.AlmostBalanced)
    (x : V) : D.imbalance x = if x ∈ G.oddVertices then 1 else 0 := by
  have eq := D.underlying_degree x
  rw [show D.underlying = G from o,DGraph.degree] at eq
  have hx := h x
  unfold DGraph.imbalance
  split
  · rename_i m
    have n := (G.odd_mem x).mp m
    rw [Nat.even_iff] at n
    omega
  rename_i m
  have n := not_not.mp (mt (G.odd_mem x).mpr m)
  rw [Nat.even_iff] at n
  omega

theorem odd_trail_partition (c : G.Connected) (pos : 0 < k) (eq : #G.oddVertices = 2*k) :
    Chain.TrailPartition G.step (fun x => x ∈ G.oddVertices)
      (fun y => y ∈ G.oddVertices) k := by
  obtain ⟨D,o,h⟩ := G.almost_balanced_orientation
  have orient : D.underlying = G := o
  have connected := D.connected_underlying.mpr (orient.symm ▸ c)
  have card : ∑ x, D.imbalance x = 2*k := by
    simp_rw [G.oriented_imbalance o h]
    rw [← card_filter,filter_mem_eq_inter,univ_inter,eq]
  obtain ⟨ts,len,nd,cover,all⟩ := D.directed_trail_partition connected pos card
  refine ⟨ts,len,nd,cover,?_⟩
  intro es m
  obtain ⟨ne,x,y,hx,hy,p,pe⟩ := all es m
  refine ⟨ne,x,y,?_,?_,?_⟩
  · by_contra n
    have b := G.oriented_imbalance o h x
    rw [DGraph.imbalance,if_neg n] at b
    omega
  · by_contra n
    have b := G.oriented_imbalance o h y
    rw [DGraph.imbalance,if_neg n] at b
    omega
  obtain ⟨q,_,qe⟩ := D.forget_walk p
  rw [← orient]
  exact ⟨q,qe.trans pe⟩

end UGraph
end Xu
