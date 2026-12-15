import XuGraph.Chapter07.CubePortLabels
import XuGraph.Chapter07.GroupCycleTable

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct
open scoped Classical
variable {B : Type*} [Group B] [NeZero n]

theorem one_change (b : Bool) :
    oneBit.label b * bit = oneBit.label (!b) := by
  revert b
  decide +kernel

theorem encode (v : Word n) (i : Fin n) :
    (binaryCube n).label v * axis i = (binaryCube n).label (flip i v) := by
  funext j
  change oneBit.label (v j) * axis i j = oneBit.label (flip i v j)
  by_cases h : j = i
  · subst j
    simpa only [entries,if_pos rfl,flip] using one_change (v i)
  simp [entries,flip,h]

def coordinate (m : Model H.Adj B) (e : B ≃ Fin n) : W ≃ Fin n := m.label.trans e

def expansion (m : Model H.Adj B) (e : B ≃ Fin n) := linked (fun _ => coordinate m e) H

def twistLabel (m : Model H.Adj B) (e : B ≃ Fin n) :
    Word n × W ≃ (Fin n → Z 2) ⋊[shifts e] B :=
  ((binaryCube n).label.prodCongr m.label).trans equivProd.symm

theorem expansion_step (m : Model H.Adj B) (e : B ≃ Fin n)
    (T : Finset B) (h : (T : Set B) = m.steps.carrier) (p q : Word n × W) :
    (expansion m e).Adj p q ↔
      (twistLabel m e p)⁻¹ * twistLabel m e q ∈ steps (shifts e) (axis (e 1)) T := by
  obtain ⟨v,i⟩ := p
  obtain ⟨w,j⟩ := q
  change (linked (fun _ => coordinate m e) H).Adj (v,i) (w,j) ↔
    (pair (shifts e) ((binaryCube n).label v) (m.label i))⁻¹ *
      pair (shifts e) ((binaryCube n).label w) (m.label j) ∈ steps (shifts e) (axis (e 1)) T
  rw [same_order,edge,at_one,encode,(binaryCube n).label.apply_eq_iff_eq,
    (binaryCube n).label.apply_eq_iff_eq,m.label.apply_eq_iff_eq,m.step,← h]
  rfl

def expansionModel [Fintype B] (m : Model H.Adj B) (e : B ≃ Fin n) :
    Model (expansion m e).Adj ((Fin n → Z 2) ⋊[shifts e] B) where
  steps := combined (shifts e) (axis (e 1)) m.steps.carrier.toFinset (axis_ne _)
    (fun i => m.steps.excludes (Set.mem_toFinset.mp i))
  label := twistLabel m e
  step := expansion_step m e _ (Set.coe_toFinset _)

theorem expansion_is_cayley {W K : Type} {H : UGraph W F} [Group K] [Fintype K]
    (m : Model H.Adj K) (e : K ≃ Fin n) : HasModel (expansion m e).Adj :=
  ⟨_,_,⟨expansionModel m e⟩⟩

end CubeRoutes

end
end Xu
