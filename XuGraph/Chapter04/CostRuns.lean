import XuGraph.Chapter04.BookCycle
import XuGraph.Chapter04.CostExercises

namespace Xu
open FlowTable
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

namespace Figure419
def six : List (Fin 12 × Bool) := [(6,false),(8,true),(7,true),(10,false),(9,true),(5,true)]
def book : Ledger 12 := ⟨g,[(Figure41.f,cycle)]⟩

theorem steps :
    (T.purge b Figure41.f).history.map Prod.snd = [six] ∧
    List.ofFn (T.purge b Figure41.f).result = List.ofFn other ∧
    List.ofFn (T.successive b).result = List.ofFn g ∧
    (T.successive b).history.map (fun t => expense b t.1) = [0,18,25,32] := by decide +kernel

theorem alternative : C.Cancel (lift other) Figure41.flow ∧
    C.cost (lift other) = 56 ∧ C.net.value (lift other) = 8 := by
  refine ⟨?_,?_,?_⟩
  · have k := T.negative_step b Figure41.valid (l := six) (by decide +kernel)
    rw [show Marking.revise T.limit Figure41.f six = other by
      funext e;exact (by decide +kernel : ∀ i, Marking.revise T.limit Figure41.f six i = other i) e] at k
    exact k
  · rw [T.expense_eq b other,show expense b other = 56 by decide +kernel];norm_num
  exact (by simpa using T.value_of (f := other) (k := 8) (by decide +kernel))

end Figure419

namespace TransportA

theorem steps :
    List.ofFn (T.klein b).result = List.ofFn g ∧
    (T.klein b).history.map (fun t => expense b t.1) = [71,66,60] ∧
    List.ofFn (T.successive b).result = List.ofFn g ∧
    (T.successive b).history.map (fun t => expense b t.1) = [0,20,30,48] := by decide +kernel

end TransportA

namespace TransportB

theorem steps :
    List.ofFn (T.klein b).result = List.ofFn g ∧ (T.klein b).history.length = 0 ∧
    List.ofFn (T.successive b).result = List.ofFn g ∧
    (T.successive b).history.map (fun t => expense b t.1) = [0,2,4] := by decide +kernel

end TransportB
end Xu
