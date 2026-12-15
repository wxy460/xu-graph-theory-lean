import XuGraph.Chapter07.CubePortModel
import XuGraph.Chapter07.LocalReach

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

namespace Example

open Cayley Cayley.Direct
abbrev V := Word 4 × Fin 4

def origin : Word 4 := fun _ => false

def order (change : Bool) (v : Word 4) : Equiv.Perm (Fin 4) :=
  if change && decide (v = origin) then Equiv.swap 0 1 else Equiv.refl _

def product (change : Bool) := linked (order change) (UGraph.cycleGraph 3)

theorem original : HasModel (product false).Adj := by
  exact expansion_is_cayley (both 1) Multiplicative.ofAdd.symm

theorem typical : (product false).VertexTransitive := by
  obtain ⟨_,_,⟨m⟩⟩ := original
  exact m.transitive

theorem at_origin (i : Fin 4) :
    beyond (order true) (origin,i) = (flip (Equiv.swap 0 1 i) origin,Equiv.swap 0 1 i) := by
  revert i
  decide +kernel

theorem elsewhere {v : Word 4} (h : v ≠ origin) : order true v = order false v := by
  simp [order,h]

def neighbors (change : Bool) (p : V) : List V :=
  [(p.1,p.2+1),(p.1,p.2-1),beyond (order change) p]

theorem four (i j : Fin 4) : (UGraph.cycleGraph 3).Adj i j ↔ j = i+1 ∨ j = i-1 := by
  revert i j
  unfold UGraph.Adj
  decide +kernel

theorem adjacency (change : Bool) (p q : V) :
    q ∈ neighbors change p ↔ (product change).Adj p q := by
  obtain ⟨v,i⟩ := p
  obtain ⟨w,j⟩ := q
  rw [product,link]
  simp only [neighbors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,four]
  rw [← or_assoc,← and_or_left,eq_comm (a := w),eq_comm (a := (w,j))]

def a : V := (origin,0)
def b : V := (flip 0 origin,1)

def ball (change : Bool) (p : V) (k : ℕ) := (LocalReach.collect (neighbors change) k p).toFinset

set_option maxHeartbeats 1000000 in
theorem count_a : (ball true a 4).card = 29 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem count_b : (ball true b 4).card = 28 := by decide +kernel

theorem different : ¬ PointSimilar (product true).Adj a b := by
  intro h
  have r : (ball true a 4).card = (ball true b 4).card :=
    LocalReach.size (adjacency true) 4 h
  rw [count_a,count_b] at r
  contradiction

theorem changed : ¬HasModel (product true).Adj := by
  rintro ⟨_,_,⟨m⟩⟩
  exact different (m.transitive a b)

theorem changes_answer :
    HasModel (product false).Adj ∧ ¬ HasModel (product true).Adj := ⟨original,changed⟩

end Example

end CubeRoutes

end
end Xu
