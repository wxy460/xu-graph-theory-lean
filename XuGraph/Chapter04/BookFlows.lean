import XuGraph.Chapter04.FlowTable

namespace Xu
open Finset FlowTable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace FlowTable
variable {n m : ℕ} (T : FlowTable n m)

def slack (f : Fin m → ℕ) (a : Fin m × Bool) :=
  if a.2 then f a.1 else T.limit a.1 - f a.1

theorem residual_slack {f : Fin m → ℕ} (v : T.Valid f) (a : Fin m × Bool) :
    T.network.residual (lift f) a = T.slack f a := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [CapacityNetwork.residual,network,lift,slack,Nat.cast_sub (v.1 i)]

def ordered (n : ℕ) :=
  (((sides n).image (fun S => S.sort (· ≤ ·))).sort (· ≤ ·)).map List.toFinset

theorem ordered_mem (S : Finset (Fin (n+2))) : S ∈ ordered n ↔ IsSide S := by
  simp only [ordered,List.mem_map,Finset.mem_sort,mem_image,mem_sides]
  constructor
  · rintro ⟨_,⟨s,h,rfl⟩,rfl⟩;simpa
  exact fun i => ⟨_,⟨_,i,rfl⟩,by simp⟩

def exportedCuts :=
  ((ordered n).map fun s => (s.sort (· ≤ ·),(T.crossing s).sort (· ≤ ·),T.cost s))

theorem exported_iff {l : List (Fin (n+2))} {u : List (Fin m)} {k : ℕ} :
    (l,u,k) ∈ T.exportedCuts ↔
      ∃ S, IsSide S ∧ S.sort (· ≤ ·) = l ∧ (T.crossing S).sort (· ≤ ·) = u ∧ T.cost S = k := by
  simp [exportedCuts,ordered_mem]

end FlowTable

namespace Figure41

def network : FlowTable 6 12 where
  ends := ![(0,1),(0,2),(3,0),(1,4),(1,5),(2,4),(2,6),(5,3),(3,6),(4,7),(5,7),(6,7)]
  limit := ![7,2,3,3,3,1,3,3,4,5,3,4]
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel

def f : Fin 12 → ℕ := ![6,2,0,3,3,1,1,1,1,4,2,2]
def S : Finset (Fin 8) := {0,1}

theorem valid : network.Valid f := by decide +kernel
theorem side : IsSide (n := 6) S := by decide

abbrev N := network.network
noncomputable abbrev flow := lift f
abbrev B := network.cut S side

theorem optimum :
    N.Maximum flow ∧ N.Minimum B ∧ N.value flow = 8 ∧ N.capacity B = 8 := by
  simpa only [Nat.cast_ofNat] using network.solution (k := 8) valid side
    (by decide +kernel) (by decide +kernel)

theorem exactly :
    network.crossing S = {1,3,4} ∧ (sides 6).card = 64 ∧
    ((sides 6).image network.crossing).card = 56 ∧
    (sides 6).filter (fun s => network.cost s = 8) = {S} := by decide +kernel

theorem residuals :
    (List.finRange 12).map (fun i => network.slack f (i,false)) =
      [1,0,3,0,0,0,2,2,3,1,1,2] ∧
    (List.finRange 12).map (fun i => network.slack f (i,true)) =
      [6,2,0,3,3,1,1,1,1,4,2,2] := by decide +kernel

theorem reachable : N.Reachable flow = (S : Set (Fin 8)) := by
  have k := (N.tight_iff_optimal optimum.1.1 B).mpr ⟨optimum.1,optimum.2.1⟩
  ext v
  constructor
  · intro h
    by_contra u
    obtain ⟨⟨e,b⟩,t,i,j⟩ := (N.graph.paired.via_cut _).mp h B.side B.start u
    cases b
    · have z := k.1 e ⟨i,j⟩
      change 0 < N.weight e - flow e at t
      rw [z,sub_self] at t;exact lt_irrefl _ t
    have z := k.2 e ⟨j,i⟩
    change 0 < flow e at t
    rw [z] at t;exact lt_irrefl _ t
  intro a
  rcases (show v = 0 ∨ v = 1 by simpa [S] using a) with rfl|rfl
  · exact N.source_mem _
  apply Relation.ReflTransGen.single
  refine ⟨(0,false),?_,rfl⟩
  change 0 < N.residual flow (0,false)
  rw [show N.residual flow _ = _ from network.residual_slack valid (0,false),
    show network.slack f (0,false) = 1 by decide]
  simp

theorem incoming :
    N.graph.Enters (N.Reachable flow) 2 ∧ flow 2 = 0 ∧ N.residual flow (2,false) = 3 ∧
      N.residual flow (2,false) ≠ flow 2 := by
  rw [reachable,show N.residual flow _ = _ from network.residual_slack valid (2,false),
    show network.slack f (2,false) = 3 by decide,show flow 2 = 0 from Nat.cast_zero]
  refine ⟨?_,rfl,by norm_num,by norm_num⟩
  change (3 : Fin 8) ∉ S ∧ (0 : Fin 8) ∈ S
  decide

end Figure41

namespace Problem411

def network : FlowTable 4 9 where
  ends := ![(0,1),(0,3),(1,3),(1,2),(3,4),(4,1),(4,2),(2,5),(4,5)]
  limit := ![3,3,2,1,1,4,2,3,3]
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel

def f : Fin 9 → ℕ := ![1,1,0,1,1,0,0,1,1]
def S : Finset (Fin 6) := {0,1,3}

theorem side : IsSide (n := 4) S := by decide

theorem optimum :
    let N := network.network
    let C := network.cut S side
    N.Maximum (lift f) ∧ N.Minimum C ∧ N.value (lift f) = 2 ∧ N.capacity C = 2 := by
  simpa only [Nat.cast_ofNat] using network.solution (f := f) (k := 2)
    (by decide +kernel) side (by decide +kernel) (by decide +kernel)

theorem cuts :
    network.crossing S = {3,4} ∧ (sides 4).card = 16 ∧
    ((sides 4).image network.crossing).card = 16 ∧
    (sides 4).filter (fun s => network.cost s = 2) = {S} := by decide +kernel

end Problem411
end Xu
