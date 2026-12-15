import XuGraph.Chapter07.RookGraph

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

namespace DistanceTable

open Shrikhande (P)

def vertices : List P := (List.finRange 4).flatMap fun i => (List.finRange 4).map (i,·)

def value (R : P → P → Bool) (x y : P) : ℕ :=
  if x = y then 0 else if R x y then 1 else 2

def table (R : P → P → Bool) := vertices.map fun x => vertices.map (value R x)

def index (x : P) := x.1.val * 4 + x.2.val

theorem get (x : P) : vertices[index x]? = some x := by
  revert x
  decide +kernel

theorem read (R : P → P → Bool) (x y : P) :
    ((table R)[index x]?).bind (·[index y]?) = some (value R x y) := by
  simp [table,get]

theorem value_eq {G : UGraph P E} (s : G.StrongParameters 6 2 2)
    (R : P → P → Bool) (h : ∀ x y, G.Adj x y ↔ R x y = true) (x y : P) :
    G.distance x y = value R x y := by
  unfold value
  by_cases e : x = y
  · subst y
    simp [distance,Chain.distance_self]
  rw [if_neg e]
  by_cases a : R x y = true
  · rw [if_pos a,Nat.cast_one]
    exact (unit_iff s.simple x y).mpr ((h x y).mpr a)
  rw [if_neg a,Nat.cast_ofNat]
  exact s.two (by decide) e (mt (h x y).mp a)

theorem shrikhande (x y : P) :
    Shrikhande.graph.distance x y = value Shrikhande.linked x y :=
  value_eq Shrikhande.parameters _ Shrikhande.link x y

theorem rook (x y : P) :
    Rook.graph.distance x y = value Rook.linked x y :=
  value_eq Rook.parameters _ Rook.link x y

theorem translation (a : P) : ∀ x y : P, Shrikhande.linked x y =
    Shrikhande.linked (x+a) (y+a) := by
  intro x y
  simp [Shrikhande.linked]

theorem point_transitive : Shrikhande.graph.VertexTransitive := by
  intro x y
  refine ⟨⟨Equiv.addRight (y-x),?_⟩,?_⟩
  · intro u v
    rw [Shrikhande.link,Shrikhande.link,translation (y-x) u v]
    rfl
  change x + (y - x) = y
  abel

theorem first_pair : Shrikhande.graph.distance (0,0) (2,2) = 2 ∧
    Rook.graph.distance (0,0) (2,2) = 2 ∧
    ¬Shrikhande.LinkedCommon Shrikhande.graph.Adj (0,0) (2,2) ∧
    ¬Shrikhande.LinkedCommon Rook.graph.Adj (0,0) (2,2) := by
  rw [shrikhande,rook]
  simp only [Shrikhande.LinkedCommon,Shrikhande.link,Rook.link]
  decide +kernel

theorem second_pair : Shrikhande.graph.distance (0,0) (1,2) = 2 ∧
    Rook.graph.distance (0,0) (1,2) = 2 ∧
    Shrikhande.LinkedCommon Shrikhande.graph.Adj (0,0) (1,2) ∧
    ¬Shrikhande.LinkedCommon Rook.graph.Adj (0,0) (1,2) := by
  rw [shrikhande,rook]
  simp only [Shrikhande.LinkedCommon,Shrikhande.link,Rook.link]
  decide +kernel

theorem same_counts : ∃ c a b, Shrikhande.graph.IntersectionNumbers c a b ∧
    Rook.graph.IntersectionNumbers c a b ∧
    ¬Shrikhande.graph.DistanceTransitive ∧ Rook.graph.DistanceTransitive :=
  ⟨_,_,_,Shrikhande.numbers,Rook.numbers,Shrikhande.not_transitive,Rook.transitive⟩

end DistanceTable

end UGraph

end
end Xu
