import XuGraph.Chapter01.HoffmanSingletonGraph
import XuGraph.Chapter01.DegreeFiveGraph
import XuGraph.Chapter01.Figure164A
import XuGraph.Chapter01.Figure164B

namespace Xu
open Finset Matrix
open scoped Classical
noncomputable section
namespace UGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  {G : UGraph V E} {d k : ℕ}

namespace HoffmanSingleton

def rowNumber (x : Point) : ℕ := x.val / 5 % 5

def slot (x : Point) : ℕ := x.val % 5

def between (x y : Point) : Bool :=
  decide (slot y = (slot x + rowNumber x * rowNumber y) % 5)

def pentagons (x y : Point) : Bool :=
  if (x.val < 25) ↔ (y.val < 25) then
    let step := if x.val < 25 then 1 else 2
    decide (rowNumber x = rowNumber y ∧
      ((slot x + step) % 5 = slot y ∨ (slot y + step) % 5 = slot x))
  else if x.val < 25 then between x y else between y x

set_option maxHeartbeats 2000000 in
theorem formula (x y : Point) : graph.Adj x y ↔ pentagons x y = true := by
  have t : ∀ a b, linked a b = pentagons a b := by decide +kernel
  rw [link,t]

theorem moore : graph.Moore 7 2 := ⟨parameters,by decide⟩

end HoffmanSingleton

def Moore57Exists : Prop :=
  ∃ (V E : Type) (H : UGraph V E) (v : Fintype V) (e : Fintype E) (de : DecidableEq V),
    letI := v
    letI := e
    letI := de
    H.Moore 57 2

theorem moore_57_data (h : G.Moore 57 2) :
    G.Simple ∧ G.Regular 57 ∧ G.order = 3250 ∧ G.size = 92625 ∧ G.diameter = 2 := by
  have r := G.moore_two_regular h (by decide)
  have n : G.order = 3250 := h.2.trans (by decide)
  have count := G.regular_count r
  exact ⟨G.moore_two_simple h (by decide),r,n,by omega,by
    simpa using diameter_exact (k := 1) h.1 (by rw [n];decide)⟩

theorem maximum_five_cases :
    maximumOrder 3 2 = 10 ∧ maximumOrder 4 2 = 15 ∧ maximumOrder 5 2 = 24 ∧
    maximumOrder 7 2 = 50 ∧ maximumOrder 3 3 = 20 :=
  ⟨maximum_three_two,maximum_four_two,maximum_five_two,maximum_seven_two,maximum_three_three⟩

end UGraph

end
end Xu
