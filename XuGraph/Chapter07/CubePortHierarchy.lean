import XuGraph.Chapter07.CubePortClique

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def wordEquiv (m : ℕ) : Word m ≃ (Fin m → Z 2) :=
  Equiv.piCongrRight fun _ => oneBit.label

def slots (m : ℕ) : Word m ≃ Fin (2^m) := Fintype.equivFinOfCardEq (by simp [Word])

theorem slotSteps (i j : Word m) : (graph m).Adj i j ↔
    (wordEquiv m i)⁻¹ * wordEquiv m j ∈ axes m := by
  cases m with
  | zero =>
    rw [UGraph.asGraph_adj]
    simp [cube,axes]
  | succ t =>
    rw [(binary _).step,← axis_steps]; rfl

theorem no_identity (m : ℕ) : 1 ∉ axes m := by
  simp [axes,axis_ne]

theorem cube_connected (m : ℕ) : (graph m).Connected := by
  cases m with
  | zero =>
    intro i j
    rw [Subsingleton.elim i j]
  | succ t => exact connected _

def hierarchy (e : Word m ≃ Fin (2^m)) := linked (fun _ => e) (graph m)

def HHC (m : ℕ) := hierarchy (slots m)

theorem hierarchy_adj (e : Word m ≃ Fin (2^m)) (u v : Word (2^m)) (i j : Word m) :
    (hierarchy e).Adj (u,i) (v,j) ↔
      (u = v ∧ ∃ k, flip k i = j) ∨ (i = j ∧ flip (e i) u = v) := by
  rw [hierarchy,same_order]
  apply or_congr_left
  apply and_congr_right
  exact fun _ => ⟨fun h => by simpa only [eq_comm] using change_dim h,
    fun ⟨k,h⟩ => h ▸ toggle k i⟩

def numbering (e : Word m ≃ Fin (2^m)) := (wordEquiv m).symm.trans e

theorem corrected_slots (e : Word m ≃ Fin (2^m)) :
    (wordEquiv m).trans (numbering e) = e := by
  ext i
  simp [numbering]

def hierarchyModel (e : Word m ≃ Fin (2^m)) :
    Model (hierarchy e).Adj ((Fin (2^m) → Z 2) ⋊[shifts (numbering e)] (Fin m → Z 2)) := by
  have t := tableModel (H := graph m) (wordEquiv m) (numbering e) (axes m) (no_identity m) slotSteps
  rw [corrected_slots] at t
  exact t

theorem problem747b (e : Word m ≃ Fin (2^m)) : HasModel (hierarchy e).Adj :=
  ⟨_,_,⟨hierarchyModel e⟩⟩

theorem hierarchy_facts (e : Word m ≃ Fin (2^m)) :
    (hierarchy e).Connected ∧ (hierarchy e).Simple ∧
    (hierarchy e).Regular (m+1) ∧ (hierarchy e).order = 2^(2^m+m) := by
  refine ⟨linked_connected _ (cube_connected m),Replacement.simple _ _
    (UGraph.asGraph_simple _).1 (UGraph.asGraph_simple _),Replacement.product_regular _ _ ?_,?_⟩
  · exact fun v => (UGraph.asGraph_degree (cube m) v).trans (cube_regular m v)
  simp [UGraph.order,pow_add,Word]

theorem example749 (m : ℕ) : HasModel (HHC m).Adj ∧ (HHC m).Connected ∧
    (HHC m).Simple ∧ (HHC m).Regular (m+1) ∧ (HHC m).order = 2^(2^m+m) :=
  ⟨problem747b _,hierarchy_facts _⟩

end Network

end CubeRoutes

end
end Xu
