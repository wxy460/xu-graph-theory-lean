import XuGraph.Chapter02.Computation.BipartiteHamilton
import XuGraph.Chapter02.Computation.ThreeBits

namespace Xu.Complexity.Stack

noncomputable section
namespace Lanes

open ThreeBits

def lineTable (n : ℕ) (h : List (List ℕ)) (j : ℕ) (b : Bool) : List ℕ :=
  let row := (List.range (n+1)).flatMap fun i =>
    let u := n+4+(j*(n+1)+i)*3
    [u,u+1,u+2] ++ if ((h[i]?).getD []).head? = some j then [i] else []
  (n+j) :: if b then row else row.reverse

def route (b x y z : Bool) :=
  let h := hits b (values x y z)
  (List.range 4).flatMap fun j =>
    lineTable (exampleRows b).length h j (decide (j = 3) || values x y z j)

def followed (b : Bool) (x y : ℕ) :=
  arcAt (exampleRows b).length 3 (exampleLit b) x y

instance (b : Bool) : DecidableRel (followed b) := by
  intro i j
  unfold followed arcAt neighbor inRow visit endPoint exampleLit
  infer_instance

def inspectRoute (b x y z : Bool) : Bool :=
  let s := route b x y z
  let n := (exampleRows b).length
  decide (s.Nodup ∧ (∀ i ∈ s, i < total n 3) ∧
    (s ++ [n]).IsChain (followed b) ∧ s.head? = some n ∧
    (s.length = total n 3 ↔ b = false ∧
      ((x = true ∧ y = false ∧ z = false) ∨ (x = false ∧ y = true ∧ z = true))))

set_option maxHeartbeats 1600000 in
theorem all_routes (b x y z : Bool) : inspectRoute b x y z = true := by
  revert b x y z
  decide +kernel

theorem route_iff (b x y z : Bool) :
    let s := route b x y z
    let n := (exampleRows b).length
    s.Nodup ∧ (∀ i ∈ s, i < total n 3) ∧
      (s ++ [n]).IsChain (followed b) ∧ s.head? = some n ∧
      (s.length = total n 3 ↔ Satisfied n 3 (exampleLit b) (values x y z)) := by
  simp only [all_answers,show values x y z 0 = x from rfl,
    show values x y z 1 = y from rfl,show values x y z 2 = z from rfl]
  exact of_decide_eq_true (all_routes b x y z)

theorem graph_answer (b : Bool) :
    satGraph (exampleRows b).length 3 (exampleLit b) ∈ hamiltonLanguage ↔ b = false :=
  (satGraph_iff _ _ _).trans ((satTree_iff _ _ _).symm.trans (tree_answer b))

theorem graph_size (b : Bool) :
    total (exampleRows b).length 3 = (if b then 68 else 55) := by
  cases b <;> rfl

end Lanes

end

end Xu.Complexity.Stack
