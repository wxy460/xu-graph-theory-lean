import XuGraph.Chapter01.DirectedMooreSpectrum
import XuGraph.Chapter01.Networks

namespace Xu
open Finset
variable {d k : ℕ}

namespace UGraph

def orders (d k : ℕ) : Set ℕ :=
  {n | ∃ (V E : Type) (D : UGraph V E) (v : Fintype V) (e : Fintype E) (de : DecidableEq V),
    letI := v
    letI := e
    letI := de
    D.DegreeDiameter d k ∧ D.order = n}

noncomputable def maximumOrder (d k : ℕ) := sSup (orders d k)

theorem order_bound {n : ℕ} (m : n ∈ orders d k) : n ≤ undirectedMoore d k := by
  obtain ⟨V,E,D,v,e,de,⟨hd,hk⟩,rfl⟩ := m
  rw [← hd]
  exact D.moore_bound hk

theorem order_bounded (d k : ℕ) : BddAbove (orders d k) :=
  ⟨undirectedMoore d k,fun _ m => order_bound m⟩

theorem maximum_mem (h : (orders d k).Nonempty) : maximumOrder d k ∈ orders d k :=
  Nat.sSup_mem h (order_bounded d k)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (D : UGraph V E)

def Maximum (d k : ℕ) := D.DegreeDiameter d k ∧ D.order = maximumOrder d k

theorem order_mem (h : D.DegreeDiameter d k) : D.order ∈ orders d k :=
  ⟨V,E,D,inferInstance,inferInstance,inferInstance,h,rfl⟩

theorem moore_maximum (h : D.Moore d k) : D.Maximum d k := by
  have m := D.order_mem h.1
  refine ⟨h.1,le_antisymm (le_csSup (order_bounded _ _) m) ?_⟩
  rw [h.2]
  exact order_bound (maximum_mem ⟨_,m⟩)

end UGraph

namespace DGraph

def orders (d k : ℕ) : Set ℕ :=
  {n | ∃ (V E : Type) (D : DGraph V E) (v : Fintype V) (e : Fintype E) (de : DecidableEq V),
    letI := v
    letI := e
    letI := de
    D.DegreeDiameter d k ∧ D.order = n}

noncomputable def maximumOrder (d k : ℕ) := sSup (orders d k)

theorem order_bound {n : ℕ} (m : n ∈ orders d k) : n ≤ directedMoore d k := by
  obtain ⟨V,E,D,v,e,de,⟨hd,hk⟩,rfl⟩ := m
  rw [← hd]
  exact D.moore_bound hk

theorem order_bounded (d k : ℕ) : BddAbove (orders d k) :=
  ⟨directedMoore d k,fun _ m => order_bound m⟩

theorem maximum_mem (h : (orders d k).Nonempty) : maximumOrder d k ∈ orders d k :=
  Nat.sSup_mem h (order_bounded d k)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (D : DGraph V E)

def Maximum (d k : ℕ) := D.DegreeDiameter d k ∧ D.order = maximumOrder d k

theorem order_mem (h : D.DegreeDiameter d k) : D.order ∈ orders d k :=
  ⟨V,E,D,inferInstance,inferInstance,inferInstance,h,rfl⟩

theorem moore_maximum (h : D.Moore d k) : D.Maximum d k := by
  have m := D.order_mem h.1
  refine ⟨h.1,le_antisymm (le_csSup (order_bounded _ _) m) ?_⟩
  rw [h.2]
  exact order_bound (maximum_mem ⟨_,m⟩)

end DGraph

namespace DGraph

theorem kautz_mem (hd : 2 ≤ d) (hk : 1 ≤ k) : d^k + d^(k-1) ∈ orders d k := by
  obtain ⟨_,reg,n⟩ := kautz_parameters hd hk
  rw [← n]
  exact order_mem _ ⟨max_of_regular _ reg,(network_diameters hd hk).2.le⟩

theorem maximum_bounds (hd : 2 ≤ d) (hk : 2 ≤ k) :
    d^(k-1) + d^k ≤ maximumOrder d k ∧
    maximumOrder d k ≤ ∑ i ∈ range k, d^(i+1) := by
  have low := kautz_mem hd (le_trans (by decide : 1 ≤ 2) hk)
  have top := maximum_mem ⟨_,low⟩
  have upper := order_bound top
  have ne : maximumOrder d k ≠ directedMoore d k := by
    intro eq
    obtain ⟨V,E,D,v,e,de,h,n⟩ := top
    exact D.no_moore hd hk ⟨h,n.trans eq⟩
  rw [directedMoore,sum_range_succ',pow_zero] at upper ne
  exact ⟨by rw [add_comm];exact le_csSup (order_bounded _ _) low,by omega⟩

theorem maximum_two (hd : 2 ≤ d) : maximumOrder d 2 = d + d^2 := by
  have b := maximum_bounds hd (by decide : 2 ≤ 2)
  simp [sum_range_succ] at b
  exact le_antisymm b.2 b.1

theorem kautz_maximum_two (hd : 2 ≤ d) :
    (kautz d 2 hd (by decide)).graph.Maximum d 2 := by
  obtain ⟨_,reg,n⟩ := kautz_parameters hd (by decide : 1 ≤ 2)
  refine ⟨⟨max_of_regular _ reg,(network_diameters hd (by decide : 1 ≤ 2)).2.le⟩,?_⟩
  rw [n,maximum_two hd,add_comm]
  simp

end DGraph
end Xu
