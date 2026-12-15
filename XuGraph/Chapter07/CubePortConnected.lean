import XuGraph.Chapter07.CayleyConnectedModel

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def binary (n : ℕ) [NeZero n] : Model (graph n).Adj (Fin n → Z 2) where
  steps := (binaryCube n).steps
  label := (binaryCube n).label
  step x y := (UGraph.asGraph_adj _ _ _).trans ((binaryCube n).step x y)

def axes (n : ℕ) : Finset (Fin n → Z 2) := univ.image axis

theorem axes_eq (n : ℕ) : (axes n : Set (Fin n → Z 2)) = Set.range axis := by
  rw [axes,coe_image,coe_univ,Set.image_univ]

theorem span (n : ℕ) : Generates (axes n) := by
  rw [Generates,axes_eq]
  exact axis_closure

theorem axis_steps (n : ℕ) [NeZero n] :
    (axes n : Set (Fin n → Z 2)) = (binary n).steps.carrier :=
  (axes_eq n).trans (vectors n).symm

theorem connected (n : ℕ) [NeZero n] : (graph n).Connected :=
  ((binary n).connected_iff _ (axis_steps n)).mpr (span n)

theorem linked_connected (e : Word n → (W ≃ Fin n)) (h : H.Connected) :
    (linked e H).Connected := Replacement.connected _ _ (connected n) h

def networkModel [Fintype B] (d : Model H.Adj B) (e : W ≃ Fin n) :
    Model (linked (fun _ => e) H).Adj ((Fin n → Z 2) ⋊[shifts (d.label.symm.trans e)] B) := by
  have h : coordinate d (d.label.symm.trans e) = e := by
    ext i
    simp only [coordinate,Equiv.trans_apply,Equiv.symm_apply_apply]
  have p := expansionModel d (d.label.symm.trans e)
  rw [expansion,h] at p
  exact p

omit [NeZero n] in
theorem generators {T : Finset B} (e : B ≃ Fin n) (h : Generates T) :
    Generates (steps (shifts e) (axis (e 1)) T) :=
  full_steps (span n) h ((axes_eq n).trans (orbit_axis e).symm)

omit [NeZero n] in
theorem symmetric {T : Finset B} (e : B ≃ Fin n) (h : invSet T = T) :
    invSet (steps (shifts e) (axis (e 1)) T) = steps (shifts e) (axis (e 1)) T :=
  (closed_iff _ (axis_ne _)).mpr ⟨h,(involutive n _).symm⟩

end Network

end CubeRoutes

end
end Xu
