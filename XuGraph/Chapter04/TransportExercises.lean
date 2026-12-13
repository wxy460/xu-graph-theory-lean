import XuGraph.Chapter04.LabelTables

namespace Xu
open FlowTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 14000

namespace Problem442

def T : FlowTable 4 9 where
  ends := fun i => #v[(0,1),(0,2),(1,2),(1,3),(2,4),(4,1),(4,3),(3,5),(4,5)][i]
  limit := fun i => #v[3,5,1,4,2,1,3,5,2][i]
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel

def f : Fin 9 → ℕ := ![3,2,0,3,2,0,0,3,2]
def S : Finset (Fin 6) := {0,2}
theorem side : IsSide (n := 4) S := by decide

theorem execution :
    (T.run 0).history.length = 2 ∧ (∀ i, (T.run 0).last.flow i = f i) ∧
    (T.run 0).last.marks.entries.toFinset = S ∧ T.crossing S = {0,4} := by decide +kernel

theorem optimum :
    T.network.Maximum (lift f) ∧ T.network.Minimum (T.cut S side) ∧
    T.network.value (lift f) = 5 ∧ T.network.capacity (T.cut S side) = 5 := by
  simpa only [Nat.cast_ofNat] using T.solution (f := f) (k := 5)
    (by decide +kernel) side (by decide +kernel) (by decide +kernel)

end Problem442

namespace Problem443

def T : FlowTable 10 25 where
  ends := fun i => #v[(1,3),(1,4),(1,6),(2,3),(2,4),(2,7),(6,3),(3,4),(3,5),(4,5),
    (5,6),(5,7),(7,4),(7,6),(3,8),(6,8),(6,9),(7,9),(7,10),(4,10),
    (0,1),(0,2),(8,11),(9,11),(10,11)][i]
  limit := fun i => #v[7,5,18,8,2,6,19,22,3,24,7,16,24,13,4,2,7,12,15,4,30,16,6,19,19][i]
  connected := by
    apply DGraph.connected_index
    unfold DGraph.Adj DGraph.Arc
    decide +kernel

def f : Fin 25 → ℕ := fun i =>
  #v[7,5,11,8,2,6,2,10,3,13,0,16,0,0,4,2,7,12,10,4,23,16,6,19,14][i]

def S : Finset (Fin 12) := {0,1,2,3,4,5,6}
theorem side : IsSide (n := 10) S := by decide

theorem execution :
    (T.run 0).history.length = 10 ∧ (∀ i, (T.run 0).last.flow i = f i) ∧
    (T.run 0).last.marks.entries.toFinset = S ∧ T.crossing S = {5,11,14,15,16,19} := by
  decide +kernel

theorem optimum :
    T.network.Maximum (lift f) ∧ T.network.Minimum (T.cut S side) ∧
    T.network.value (lift f) = 39 ∧ T.network.capacity (T.cut S side) = 39 := by
  simpa only [Nat.cast_ofNat] using T.solution (f := f) (k := 39)
    (by decide +kernel) side (by decide +kernel) (by decide +kernel)

def Plan (g : Fin 20 → ℝ) : Prop :=
  (∀ i, 0 ≤ g i ∧ g i ≤ T.limit (Fin.castAdd 5 i)) ∧
  g 0 + g 3 + g 6 = g 7 + g 8 + g 14 ∧
  g 1 + g 4 + g 7 + g 12 = g 9 + g 19 ∧
  g 8 + g 9 = g 10 + g 11 ∧
  g 2 + g 10 + g 13 = g 6 + g 15 + g 16 ∧
  g 5 + g 11 = g 12 + g 13 + g 17 + g 18

def shipments (g : Fin 20 → ℝ) := (g 0 + g 1 + g 2, g 3 + g 4 + g 5)
def deliveries (g : Fin 20 → ℝ) := (g 14 + g 15, g 16 + g 17, g 18 + g 19)

theorem bound {g : Fin 20 → ℝ} (h : Plan g) :
    (shipments g).1 + (shipments g).2 =
      (deliveries g).1 + (deliveries g).2.1 + (deliveries g).2.2 ∧
    (shipments g).1 + (shipments g).2 ≤ 39 := by
  obtain ⟨b,a,c,d,e,j⟩ := h
  dsimp [shipments,deliveries]
  constructor
  · linarith
  have cap (i : Fin 20) (k : ℕ) (h : T.limit (Fin.castAdd 5 i) = k) : g i ≤ k :=
    h ▸ (b i).2
  have u := cap 5 6 rfl
  have v := cap 11 16 rfl
  have w := cap 14 4 rfl
  have x := cap 15 2 rfl
  have y := cap 16 7 rfl
  have z := cap 19 4 rfl
  norm_num only [Nat.cast_ofNat] at u v w x y z
  linarith only [a,c,d,e,u,v,w,x,y,z,(b 12).1,(b 13).1]

def plan (i : Fin 20) : ℝ := f (Fin.castAdd 5 i)

theorem best :
    Plan plan ∧ shipments plan = (23,16) ∧ deliveries plan = (6,19,14) := by
  have r : T.Valid f := by decide +kernel
  refine ⟨⟨fun i => ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (r.1 _)⟩,?_⟩,?_⟩
  · unfold plan
    norm_cast
  dsimp [shipments,deliveries,plan]
  simp only [Prod.mk.injEq]
  norm_cast

end Problem443
end Xu
