import XuGraph.Chapter02.Computation.SteinerHardness

namespace Xu.Complexity.Stack

namespace ThreeBits

open scoped Classical

def exampleRows (second : Bool) : List (List (ℕ × Bool)) :=
  if second then [[(0,true)],[(0,false),(1,true)],[(1,false),(2,true)],[(2,false)]]
  else [[(0,true),(1,true)],[(1,false),(2,true)],[(0,false),(2,false)]]

def exampleLit (b : Bool) (i j : ℕ) (v : Bool) :=
  (j,v) ∈ (exampleRows b)[i]?.getD []

def hit (b : Bool) (w : Valuation) (i : ℕ) :=
  (List.range 3).filter fun j => decide ((j,w j) ∈ (exampleRows b)[i]?.getD [])

def hits (b : Bool) (w : Valuation) :=
  (List.range (exampleRows b).length).map (hit b w)

def values (x y z : Bool) : Valuation := fun i => if i = 0 then x else if i = 1 then y else z

def table (b : Bool) :=
  (List.range 8).map fun i =>
    let w := values (decide (4 ≤ i)) (decide (2 ≤ i%4)) (decide (i%2 = 1))
    ([w 0,w 1,w 2],hits b w)

theorem hit_iff (b : Bool) (w : Valuation) :
    Satisfied (exampleRows b).length 3 (exampleLit b) w ↔ [] ∉ hits b w := by
  simp only [Satisfied,hits,List.mem_map,List.mem_range,not_exists,not_and]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  have aux (r : List ℕ) : (¬r = []) ↔ ∃ j, j ∈ r := by cases r <;> simp
  rw [aux]
  simp [hit,exampleLit]

theorem same_values (b : Bool) (w : Valuation) :
    hits b w = hits b (values (w 0) (w 1) (w 2)) := by
  have l (i) : hit b w i = hit b (values (w 0) (w 1) (w 2)) i := by
    apply List.filter_congr
    intro j hj
    have d := List.mem_range.mp hj
    interval_cases j <;> rfl
  exact List.map_congr_left fun i _ => l i

theorem rows_cases (b x y z : Bool) :
    [] ∉ hits b (values x y z) ↔
      b = false ∧ ((x = true ∧ y = false ∧ z = false) ∨
      (x = false ∧ y = true ∧ z = true)) := by
  revert b x y z
  decide

theorem all_answers (b : Bool) (w : Valuation) :
    Satisfied (exampleRows b).length 3 (exampleLit b) w ↔
      b = false ∧ ((w 0 = true ∧ w 1 = false ∧ w 2 = false) ∨
      (w 0 = false ∧ w 1 = true ∧ w 2 = true)) := by
  rw [hit_iff,same_values,rows_cases]

theorem tree_answer (b : Bool) :
    satTree (exampleRows b).length 3 (exampleLit b) ∈ steinerLanguage ↔ b = false := by
  rw [satTree_iff]
  exact ⟨fun ⟨_,a⟩ => ((all_answers _ _).mp a).1,fun h =>
    ⟨values true false false,(all_answers _ _).mpr ⟨h,.inl ⟨rfl,rfl,rfl⟩⟩⟩⟩

end ThreeBits

end Xu.Complexity.Stack
