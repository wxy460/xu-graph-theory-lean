import XuGraph.Chapter01.Chains
import Mathlib.Data.Fin.VecNotation

namespace Xu
namespace UGraph

def pathGraph (n : ℕ) : UGraph (Fin (n+1)) (Fin n) :=
  ⟨inferInstance,fun e => s(e.castSucc,e.succ)⟩

def cycleGraph (n : ℕ) : UGraph (Fin (n+1)) (Fin (n+1)) :=
  ⟨inferInstance,fun e => s(e,e+1)⟩

theorem counts (n : ℕ) :
    (pathGraph n).order = n+1 ∧ (pathGraph n).size = n ∧
    (cycleGraph n).order = n+1 ∧ (cycleGraph n).size = n+1 := by
  simp [order,size]

end UGraph

namespace Figure126

def D : DGraph (Fin 5) (Fin 9) :=
  ⟨inferInstance, ![(0,4),(4,4),(3,4),(2,3),(3,2),(4,2),(2,1),(1,4),(1,0)]⟩

def W : D.Walk 0 2 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 4) 1 (by decide) (
  .cons (y := 3) 2 (by decide) (
  .cons (y := 4) 2 (by decide) (
  .cons (y := 1) 7 (by decide) (
  .cons (y := 2) 6 (by decide) (.nil 2))))))

def T : D.Walk 0 2 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 4) 1 (by decide) (
  .cons (y := 1) 7 (by decide) (
  .cons (y := 2) 6 (by decide) (.nil 2))))

def P : D.Walk 0 2 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 1) 7 (by decide) (
  .cons (y := 2) 6 (by decide) (.nil 2)))

def Wdir : D.DirectedWalk 0 2 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 4) 1 (by decide) (
  .cons (y := 2) 5 (by decide) (
  .cons (y := 3) 3 (by decide) (
  .cons (y := 4) 2 (by decide) (
  .cons (y := 2) 5 (by decide) (.nil 2))))))

def Tdir : D.DirectedWalk 0 2 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 4) 1 (by decide) (
  .cons (y := 2) 5 (by decide) (.nil 2)))

def Pdir : D.DirectedWalk 0 2 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 2) 5 (by decide) (.nil 2))

def C : D.DirectedWalk 0 0 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 4) 1 (by decide) (
  .cons (y := 2) 5 (by decide) (
  .cons (y := 1) 6 (by decide) (
  .cons (y := 0) 8 (by decide) (.nil 0)))))

def Cdir : D.DirectedWalk 0 0 :=
  .cons (y := 4) 0 (by decide) (
  .cons (y := 2) 5 (by decide) (
  .cons (y := 1) 6 (by decide) (
  .cons (y := 0) 8 (by decide) (.nil 0))))

theorem undirected_examples : W.length = 6 ∧ ¬W.Trail ∧ T.length = 4 ∧ T.Trail ∧ ¬T.Path ∧
    P.length = 3 ∧ P.Path := by
  unfold Chain.Path Chain.Trail
  decide

theorem directed_examples :
    Wdir.length = 6 ∧ ¬Wdir.Trail ∧ Tdir.length = 3 ∧ Tdir.Trail ∧ ¬Tdir.Path ∧
    Pdir.length = 2 ∧ Pdir.Path ∧ C.length = 5 ∧ C.Circuit ∧ ¬C.Cycle ∧
    Cdir.length = 4 ∧ Cdir.Cycle := by
  unfold Chain.Cycle Chain.Circuit Chain.Path Chain.Trail Chain.Closed
  decide

end Figure126
end Xu
