import XuGraph.Chapter03.Figure324

namespace Xu.Figure324
open Finset
set_option maxHeartbeats 4200000

def table : Fin 14 → Fin 6 × List (Fin 9 × Fin 6) × List (Fin 5) := ![
  (0,[(0,1),(2,2),(1,0)],[1]),
  (3,[(6,4),(8,5),(7,3)],[3]),
  (0,[(0,1),(5,5),(8,4),(3,0)],[0,1,2,3]),
  (0,[(1,2),(4,3),(6,4),(3,0)],[0]),
  (1,[(2,2),(4,3),(7,5),(5,1)],[2]),
  (0,[(0,1),(5,5),(7,3),(4,2),(1,0)],[1,2]),
  (0,[(0,1),(2,2),(4,3),(6,4),(3,0)],[0,1]),
  (0,[(0,1),(5,5),(7,3),(6,4),(3,0)],[0,1,2]),
  (0,[(1,2),(2,1),(5,5),(8,4),(3,0)],[0,2,3]),
  (0,[(1,2),(4,3),(7,5),(8,4),(3,0)],[0,3]),
  (1,[(2,2),(4,3),(6,4),(8,5),(5,1)],[2,3]),
  (0,[(0,1),(5,5),(8,4),(6,3),(4,2),(1,0)],[1,2,3]),
  (0,[(0,1),(2,2),(4,3),(7,5),(8,4),(3,0)],[0,1,3]),
  (0,[(1,2),(2,1),(5,5),(7,3),(6,4),(3,0)],[0,2])]

def cycle (i : Fin 14) := ((table i).2.1.map Prod.fst).toFinset
def shore (i : Fin 14) : Set (Fin 5) := {x | x ∈ (table i).2.2}

theorem pairs (i : Fin 14) :
    Chain.CycleEdges G.step (cycle i) ∧ H.Bond (cycle i) ∧
      ∀ e, e ∈ cycle i ↔ e ∈ H.cut (shore i) := by
  have k : ∀ j, routeOK G (table j).1 (table j).2.1 := by decide +kernel
  have w : ∀ j e, e ∈ cycle j ↔ ¬((other e).1 ∈ (table j).2.2 ↔
      (other e).2 ∈ (table j).2.2) := by decide +kernel
  have c : Chain.CycleEdges G.step (cycle i) := route_cycle G _ _ (k i)
  exact ⟨c,(duality _).mp c,fun e => (w i e).trans (H.sides (S := shore i)
    (show H.ends e = s((other e).1,(other e).2) from rfl)).symm⟩

def splitPair : Finset (Fin 9) := {0,1,2,6,7,8}

theorem all_pairs (B : Finset (Fin 9)) :
    Chain.CycleEdges G.step B ↔ ∃! i, cycle i = B := by
  classical
  have d : ∀ i j, cycle i = cycle j → i = j := by decide +kernel
  suffices Chain.CycleEdges G.step B → B ∈ univ.image cycle by
    constructor
    · intro c
      obtain ⟨i,_,rfl⟩ := mem_image.mp (this c)
      exact ⟨i,rfl,fun j => d j i⟩
    rintro ⟨i,rfl,_⟩
    exact (pairs i).1
  let C := insert ∅ (insert splitPair (univ.image cycle))
  have y : C.card = 16 := by decide +kernel
  obtain ⟨T,f,t⟩ := G.fundamental_system_exists
  have a := t.basis.size
  rw [G.connected_iff_one.mp block.1] at a
  change Tᶜ.card + 6 = 9 + 1 at a
  have size := t.basis.enumerate
  rw [show Tᶜ.card = 4 by omega] at size
  have sub : C ⊆ univ.filter G.EvenOn := by
    intro S h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp h with rfl|p
    · intro x;simp [UGraph.degreeOn]
    rcases mem_insert.mp p with rfl|q
    · have b : ∀ x, G.degreeOn splitPair x = 2 ∨ G.degreeOn splitPair x = 0 := by decide +kernel
      intro x
      rcases b x with j|j <;> rw [j] <;> decide
    obtain ⟨i,_,rfl⟩ := mem_image.mp q
    exact (G.cycle_degree (pairs i).1).1
  have eq := eq_of_subset_of_card_le sub (by rw [size,y];decide)
  intro c
  have b : B ∈ C := eq.symm ▸ mem_filter.mpr ⟨mem_univ _,(G.cycle_degree c).1⟩
  rcases mem_insert.mp b with rfl|j
  · exact (c.nonempty.ne_empty rfl).elim
  rcases mem_insert.mp j with rfl|j
  · exact ((by decide +kernel : cycle 0 ≠ splitPair)
      (G.cycle_subset_eq c (by decide +kernel) (pairs 0).1)).elim
  exact j

end Xu.Figure324
