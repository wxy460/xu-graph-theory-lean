import XuGraph.Chapter03.SimpleArcs
import XuGraph.Chapter03.Surfaces

namespace Xu.UGraph
open Set unitInterval
noncomputable section
variable {V E : Type*} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {G : UGraph V E}

def Representation.Straight (R : G.Representation X) : Prop :=
  ∀ e, R.curve e = Path.segment (R.point (R.first e)) (R.point (R.last e))

def StraightPlanar (G : UGraph V E) := ∃ R : G.PlaneGraph, R.Straight

theorem StraightPlanar.planar (s : G.StraightPlanar) : G.Planar :=
  ⟨s.choose⟩

theorem segment_inj {a b : X} (h : a ≠ b) : Function.Injective (Path.segment a b) := by
  intro t u e
  rw [Path.segment_apply,Path.segment_apply] at e
  exact Subtype.ext (AffineMap.lineMap_injective ℝ h e)

theorem segment_interior {a b : X} {z : X} {u : I}
    (e : z = Path.segment a b u) (l : z ≠ a) (r : z ≠ b) :
    u ∈ Ioo (0 : I) 1 := by
  refine ⟨lt_of_le_of_ne (bot_le (a := u)) ?_,lt_of_le_of_ne (le_top (a := u)) ?_⟩
  · rintro rfl
    exact l (e.trans (Path.segment a b).source)
  · rintro rfl
    exact r (e.trans (Path.segment a b).target)

def segmentMap (G : UGraph V E) (P : V ↪ X) (f l : E → V)
    (k : ∀ e, s(f e,l e) = G.ends e) (ne : ∀ e, f e ≠ l e)
    (avoid : ∀ e t, t ∈ Ioo (0 : I) 1 → ∀ v, Path.segment (P (f e)) (P (l e)) t ≠ P v)
    (meet : ∀ e a, e ≠ a → ∀ t ∈ Ioo (0 : I) 1, ∀ u ∈ Ioo (0 : I) 1,
        Path.segment (P (f e)) (P (l e)) t ≠ Path.segment (P (f a)) (P (l a)) u) :
    G.Representation X where
  point := P
  first := f
  last := l
  endpoints := k
  curve e := Path.segment _ _
  avoids := avoid
  unique e t ht a u eq := by
    by_cases h : e = a
    · subst a;exact ⟨rfl,segment_inj (P.injective.ne (ne e)) eq⟩
    exact False.elim (meet e a h t ht u (segment_interior eq (avoid e t ht _) (avoid e t ht _)) eq)

end
end Xu.UGraph
