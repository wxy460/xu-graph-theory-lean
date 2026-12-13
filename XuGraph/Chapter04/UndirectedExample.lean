import XuGraph.Chapter04.PostalCycles
import XuGraph.Chapter04.PostalCertificate

namespace Xu.Exercise465
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def D : DGraph (Fin 6) (Fin 11) :=
  ⟨inferInstance,fun i => #v[(0,3),(0,1),(0,4),(1,3),(1,2),(1,4),
    (2,3),(2,4),(2,5),(3,5),(4,5)][i]⟩

def w : Fin 11 → ℕ := ![5,4,1,1,2,2,2,3,2,3,6]
def price : Fin 6 → ℕ := ![0,3,4,4,1,6]
def tour : List (Fin 11 × Bool) := [(2,false),(7,true),(8,false),(10,true),(2,true),
  (0,false),(9,false),(8,true),(7,false),(5,true),(3,false),(6,true),(4,true),(1,true)]
def extra : Finset (Fin 11) := {2,7,8}
def cycles := D.underlying.cycleLists (List.finRange 11)

theorem pair : D.underlying.EndParity 0 5 := by
  simp only [UGraph.EndParity,Nat.even_iff]
  decide +kernel

theorem totals : (∑ i, w i) = 31 ∧ (∑ i ∈ extra, w i) = 6 ∧
    (tour.map fun a => w a.1).sum = 37 ∧
    ∀ i, i ∈ extra ↔ 0 < (tour.map Prod.fst).count i - 1 := by decide +kernel

theorem lower {r : Fin 6} (p : D.Walk r r) (h : p.Postal) :
    (37 : ℝ) ≤ p.pathWeight (fun i => (w i : ℝ)) := by
  have lipschitz : ∀ i u v, D.underlying.ends i = s(u,v) → price v ≤ w i + price u := by decide +kernel
  have b := D.underlying.postal_price_bound pair (fun i => (w i : ℝ))
    (fun i => Nat.cast_pos.mpr ((by decide +kernel : ∀ e, 0 < w e) i))
    (fun i => (price i : ℝ)) (fun i u v a => sub_le_iff_le_add.mpr (by dsimp only; exact_mod_cast lipschitz i u v a)) p h
  dsimp only at b
  rw [← Nat.cast_sum,totals.1,show price 5 = 6 from rfl,show price 0 = 0 from rfl] at b
  norm_num at b
  exact b

theorem result :
    ∃ p : D.Walk 0 0, p.edges = tour.map Prod.fst ∧ D.underlying.repeatedEdges p = extra ∧
      p.OptimalPost (fun e => (w e : ℝ)) ∧ p.pathWeight (fun i => (w i : ℝ)) = 37 := by
  obtain ⟨q,e⟩ := D.paired.follows_walk (x := 0) (y := 0) (l := tour) (by decide +kernel)
  obtain ⟨p,d⟩ := D.paired_project q
  rw [e] at d
  have all (i) : i ∈ p.edges := d.symm ▸ ((by decide +kernel : ∀ j, j ∈ tour.map Prod.fst) i)
  have post : p.Postal := by
    refine ⟨all,fun v => ?_⟩
    obtain ⟨i,m⟩ := (by decide +kernel : ∀ v, ∃ i, v ∈ D.underlying.ends i) v
    exact p.vertex_of_edge (ends := D.underlying.ends) (fun _ _ _ k => k) (all i) m
  have t : p.pathWeight (fun i => (w i : ℝ)) = 37 := by
    simp only [Chain.pathWeight,d,List.map_map,Function.comp_def]
    have te := congrArg (Nat.cast : ℕ → ℝ) totals.2.2.1
    simpa only [Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_ofNat] using te
  refine ⟨p,d,?_,⟨post,fun _ u b => t.symm ▸ lower u b⟩,t⟩
  ext i
  rw [UGraph.repeatedEdges,mem_filter,Chain.repeats,d,totals.2.2.2]
  simp

theorem all_cycles (C : Finset (Fin 11)) :
    Chain.CycleEdges D.underlying.step C ↔ ∃ L ∈ cycles, L.toFinset = C :=
  D.underlying.lists_all_cycles (by simp) _

theorem half (C : Finset (Fin 11)) (c : Chain.CycleEdges D.underlying.step C) :
    2 * (∑ i ∈ C ∩ extra, w i) ≤ ∑ i ∈ C, w i := by
  obtain ⟨p,_,e,h,_⟩ := result
  have pos := (by decide +kernel : ∀ i, 0 < w i)
  have k := ((D.underlying.guan_criterion p h.1 _ (fun i => Nat.cast_pos.mpr (pos i))).mp h).2 C c
  rw [e] at k
  exact_mod_cast k

end Xu.Exercise465
