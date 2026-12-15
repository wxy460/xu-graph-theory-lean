import XuGraph.Chapter07.StrongDistance
import XuGraph.Chapter01.LineObstructions

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

namespace Shrikhande

abbrev P := Fin 4 × Fin 4

def steps : List P := [(1,0),(0,1),(1,1),(3,0),(0,3),(3,3)]

def linked (u v : P) : Bool := decide ((v.1-u.1,v.2-u.2) ∈ steps)

def raw : SimpleGraph P where
  Adj u v := linked u v = true
  symm := by
    change ∀ ⦃u v⦄, linked u v = true → linked v u = true
    decide +kernel
  loopless := ⟨by
    change ∀ u, ¬linked u u = true
    decide +kernel⟩

def graph := asGraph raw

theorem link (u v : P) : graph.Adj u v ↔ linked u v = true := asGraph_adj raw u v

theorem counts (u : P) : graph.valency u = 6 := by
  have t : ∀ u : P, #{v | linked u v = true} = 6 := by decide +kernel
  rw [← t u,valency]
  congr 1
  ext z
  simp [link]

set_option maxHeartbeats 5000000 in
theorem common (u v : P) (h : u ≠ v) : graph.shared u v = 2 := by
  have t : ∀ a b : P, a ≠ b → #{z | linked a z = true ∧ linked b z = true} = 2 := by
    decide +kernel
  rw [← t u v h,shared]
  congr 1
  ext z
  simp [link]

theorem parameters : graph.StrongParameters 6 2 2 := by
  refine ⟨asGraph_simple raw,counts,fun x y h => common x y ?_,fun x y n _ => common x y n⟩
  rintro rfl
  exact raw.loopless.irrefl x ((link x x).mp h)

theorem regular : graph.DistanceRegular := parameters.regular (by decide)

theorem numbers : graph.IntersectionNumbers (StrongParameters.backward 2)
    (StrongParameters.level 6 2 2) (StrongParameters.forward 6 2) :=
  parameters.numbers (by decide)

theorem distance_one_two : graph.distance (0,0) (1,2) = 2 :=
  parameters.two (by decide) (by decide) (by rw [link]; decide)

theorem distance_zero_two : graph.distance (0,0) (0,2) = 2 :=
  parameters.two (by decide) (by decide) (by rw [link]; decide)

theorem diameter : graph.diameter = 2 := le_antisymm (parameters.small (by decide))
  (distance_one_two ▸ Chain.distance_le_diameter _ (0,0) (1,2))

def LinkedCommon {A : Type*} (R : A → A → Prop) (x y : A) : Prop :=
  ∃ a b, R x a ∧ R y a ∧ R x b ∧ R y b ∧ R a b

theorem preserve {A : Type*} {R : A → A → Prop} {x y : A} (p : relGroup R)
    (h : LinkedCommon R x y) : LinkedCommon R (p.val x) (p.val y) := by
  obtain ⟨a,b,j,k,l,m,n⟩ := h
  exact ⟨p.val a,p.val b,(p.property _ _).mp j,(p.property _ _).mp k,
    (p.property _ _).mp l,(p.property _ _).mp m,(p.property _ _).mp n⟩

theorem meet : LinkedCommon graph.Adj (0,0) (1,2) := by
  refine ⟨(0,1),(1,1),?_⟩
  simp only [link]
  decide

theorem apart : ¬LinkedCommon graph.Adj (0,0) (0,2) := by
  simp only [LinkedCommon,link]
  decide +kernel

theorem not_transitive : ¬graph.DistanceTransitive := by
  intro h
  obtain ⟨p,s,t⟩ := h.2 (0,0) (1,2) (0,0) (0,2) (distance_one_two.trans distance_zero_two.symm)
  have m := preserve p meet
  rw [s,t] at m
  exact apart m

theorem counterexample : graph.DistanceRegular ∧ ¬graph.DistanceTransitive :=
  ⟨regular,not_transitive⟩

end Shrikhande

end UGraph

end
end Xu
