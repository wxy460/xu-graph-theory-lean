import XuGraph.Chapter05.JobMatching

namespace Xu.Assignment.Jobs
open Finset

variable {n : ℕ} {t : Board (n+1) ℕ} {p : Order n}

def routes (t : Board (n+1) ℕ) (k : ℕ) :=
  (orders (n+1)).filter (fun p => decide (cost t p = k))

def preferred (t : Board (n+1) ℕ) :=
  (orders (n+1)).filter (fun p => decide (Follows t p))

theorem mem_routes (k : ℕ) :
    p ∈ routes t k ↔ IsDiagonal p ∧ cost t p = k := by
  simp [routes,mem_orders]

theorem mem_preferred : p ∈ preferred t ↔ IsDiagonal p ∧ Follows t p := by
  simp [preferred,mem_orders]

theorem optimal_routes (h : ∀ i j, i ≠ j → 1 ≤ t i j)
    (a : IsDiagonal p) (e : cost t p = n) :
    Best t p ∧ (∀ q, Best t q ↔ q ∈ routes t n) ∧
      {q | Best t q}.ncard = (routes t n).length := by
  have low (q : Order n) (b : IsDiagonal q) : n ≤ cost t q := by
    simpa using unit_bound h b
  have b : Best t p := ⟨a,fun q u => e.trans_le (low q u)⟩
  have eq (q : Order n) : Best t q ↔ q ∈ routes t n := by
    rw [mem_routes]
    exact ⟨fun m => ⟨m.1,le_antisymm ((m.2 p a).trans_eq e) (low q m.1)⟩,
      fun m => ⟨m.1,fun r w => m.2.trans_le (low r w)⟩⟩
  refine ⟨b,eq,?_⟩
  rw [show {q | Best t q} = (↑(routes t n).toFinset : Set _) by ext; simp [eq],
    Set.ncard_coe_finset,routes,List.toFinset_card_of_nodup ((unique_orders _).filter _)]

def exampleTable : Board 6 ℕ :=
  ![![0,5,3,4,2,1],![1,0,1,2,3,2],![2,5,0,1,2,3],
    ![1,4,4,0,1,2],![1,3,4,5,0,5],![4,4,2,3,1,0]]

def exerciseTable : Board 6 ℕ :=
  ![![0,3,2,5,1,3],![2,0,4,5,4,1],![1,3,0,1,2,2],
    ![4,2,2,0,1,3],![3,1,4,5,0,2],![2,5,3,1,2,0]]

def reverseMiddle : Order 5 := ![0,3,2,1,4,5]
def viaFive : Order 5 := ![1,2,3,4,0,5]
def viaSix : Order 5 := ![1,2,3,0,5,4]
def answer : Order 5 := ![2,0,4,1,5,3]

theorem initial :
    IsDiagonal (id : Order 5) ∧ cost exampleTable id = 13 ∧
    IsDiagonal reverseMiddle ∧ cost exampleTable reverseMiddle = 21 := by
  unfold IsDiagonal
  simp only [← Finite.injective_iff_bijective,Function.Injective]
  decide +kernel

set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

theorem example_best : Best exampleTable viaFive ∧ Best exampleTable viaSix ∧
    viaFive ≠ viaSix ∧ cost exampleTable viaFive = 5 ∧ cost exampleTable viaSix = 5 ∧
    Follows exampleTable viaFive ∧ Follows exampleTable viaSix ∧
    {p | Best exampleTable p}.ncard = 2 := by
  have h : ∀ i j, i ≠ j → 1 ≤ exampleTable i j := by decide +kernel
  have u : IsDiagonal viaFive ∧ IsDiagonal viaSix := by
    unfold IsDiagonal
    simp only [← Finite.injective_iff_bijective,Function.Injective]
    decide +kernel
  have a := optimal_routes h u.1 (by decide +kernel)
  have b := optimal_routes h u.2 (by decide +kernel)
  exact ⟨a.1,b.1,fun e => (by decide : viaFive 3 ≠ viaSix 3) (congrFun e _),
    by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    a.2.2.trans (by decide +kernel)⟩

theorem exercise_best : Best exerciseTable answer ∧ cost exerciseTable answer = 5 ∧
    Follows exerciseTable answer ∧ {p | Best exerciseTable p}.ncard = 1 := by
  have u : IsDiagonal answer := by
    rw [IsDiagonal,← Finite.injective_iff_bijective]
    unfold Function.Injective
    decide +kernel
  have a := optimal_routes (t := exerciseTable) (by decide +kernel) u (by decide +kernel)
  exact ⟨a.1,by decide +kernel,by decide +kernel,a.2.2.trans (by decide +kernel)⟩

theorem count_paths :
    (orders 6).length = 720 ∧ (preferred exampleTable).length = 32 ∧
      (preferred exerciseTable).length = 13 := by decide +kernel

def small : Board 3 ℕ := ![![0,1,3],![3,0,2],![4,1,0]]

theorem shorter_counterexample : Best small id ∧ cost small id = 3 ∧
    ¬ Follows small id ∧ (∀ q, Best small q → q = id) ∧
    (∀ q, IsDiagonal q → Follows small q → 4 ≤ cost small q) ∧
    (∃ q, IsDiagonal q ∧ Follows small q ∧ cost small q = 4) := by
  have a : ∀ q ∈ orders 3, 3 ≤ cost small q ∧ (cost small q = 3 → ∀ i, q i = i) ∧
      (Follows small q → 4 ≤ cost small q) := by decide +kernel
  have u : IsDiagonal (![0,2,1] : Order 2) := by
    rw [IsDiagonal,← Finite.injective_iff_bijective]
    unfold Function.Injective
    decide +kernel
  have c : cost small id = 3 := by decide +kernel
  refine ⟨⟨Function.bijective_id,fun q h => c.trans_le (a q (mem_orders.mpr h)).1⟩,
    c,by decide +kernel,?_,fun q h => (a q (mem_orders.mpr h)).2.2,
    _,u,by decide +kernel,by decide +kernel⟩
  intro q h
  obtain ⟨b,d,_⟩ := a q (mem_orders.mpr h.1)
  exact funext (d (le_antisymm ((h.2 id Function.bijective_id).trans_eq c) b))

end Xu.Assignment.Jobs
