import XuGraph.Chapter06.TwoRim
import XuGraph.Chapter06.BeltFour
import XuGraph.Chapter06.Tait

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {k m : ℕ}
  {x y z : V} {e f : E}

structure DiskPattern where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  H : UGraph V E
  R : H.PlaneGraph
  valid : R.Configuration

attribute [instance] DiskPattern.fv DiskPattern.fe

namespace DiskPattern

def Inside (C : DiskPattern) (u : C.V) :=
  ∀ e ∈ C.R.boundary C.R.exterior, ¬ C.H.Inc e u

def Occurs (C : DiskPattern) (G : UGraph V E) :=
  ∃ (f : C.V ↪ V) (g : C.E ↪ E), C.H.Preserves G f g ∧
    ∀ u, C.Inside u → ∀ v, G.Adj (f u) v → ∃ w, C.H.Adj u w ∧ f w = v

def Unavoidable (F : Finset DiskPattern) (n : ℕ) :=
  ∀ {X A : Type} [Fintype X] [Fintype A] (K : UGraph X A),
    n ≤ K.order → K.MaximalPlanar → ∃ C ∈ F, C.Occurs K

def O : DiskPattern where
  V := TwoRim.V₂
  E := TwoRim.E₂
  H := TwoRim.H
  R := TwoRim.configuration.choose
  valid := TwoRim.configuration.choose_spec.1

def round (n : ℕ) : DiskPattern where
  V := Option (WheelIndex n)
  E := WheelIndex n ⊕ WheelIndex n
  H := wheel n
  R := (Wheel.configuration n).choose
  valid := (Wheel.configuration n).choose_spec.1

def collection : Finset DiskPattern := {O,round 0,round 1,round 2}

theorem no_O (s : G.Simple) : ¬ O.Occurs G := by
  rintro ⟨f,g,p,_⟩
  exact TwoRim.repeated.2 ((p.simple s).2 TwoRim.repeated.1)

theorem order_round {n : ℕ} [Fintype V] (h : (round n).Occurs G) : n+4 ≤ G.order := by
  obtain ⟨f,_⟩ := h
  rw [← Wheel.order]
  exact Fintype.card_le_of_injective f f.injective

theorem three_exception : (Grid.graph Grid.triE).MaximalPlanar ∧
    ¬∃ C ∈ collection, C.Occurs (Grid.graph Grid.triE) := by
  have h : (Grid.graph Grid.triE).MaximalPlanar := Grid.triangle_triangulation.1
  refine ⟨h,?_⟩
  rintro ⟨C,j,p⟩
  simp only [collection,Finset.mem_insert,Finset.mem_singleton] at j
  rcases j with rfl|rfl|rfl|rfl
  · exact no_O h.1 p
  all_goals have t := order_round p; exact absurd t (by decide)

theorem center (n : ℕ) (v : Option (WheelIndex n)) : (round n).Inside v ↔ v = none := by
  let B := (Wheel.configuration n).choose
  have w := (Wheel.configuration n).choose_spec.2
  change (∀ e ∈ B.boundary B.exterior, ¬(wheel n).Inc e v) ↔ _
  have w' (e) : e ∈ B.boundary B.exterior ↔ ∃ p : WheelIndex n, Sum.inl p = e := by
    rw [show e ∈ B.boundary B.exterior ↔ _ from w e]
    simp [Wheel.ringEdges]
  simp only [w']
  cases v with
  | none =>
    refine iff_of_true ?_ rfl
    rintro e ⟨p,rfl⟩
    change none ∉ s(some p,some (p+1))
    simp
  | some p =>
    refine iff_of_false (fun m => m (.inl p) ⟨p,rfl⟩ ?_) (by simp)
    change some p ∈ s(some p,some (p+1))
    simp

end DiskPattern

end

end Xu.UGraph
