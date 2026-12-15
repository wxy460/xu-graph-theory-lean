import XuGraph.Chapter07.CubePortRing

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

open Cayley Cayley.Direct Cayley.Twist SemidirectProduct Multiplicative
open scoped Classical

namespace Network
variable {m : ℕ} {B : Type*} [Group B] [NeZero n]

def label (f : W ≃ B) (e : B ≃ Fin n) :
    Word n × W ≃ (Fin n → Z 2) ⋊[shifts e] B :=
  ((binaryCube n).label.prodCongr f).trans equivProd.symm

theorem direct (f : W ≃ B) (e : B ≃ Fin n) (T : Finset B)
    (localStep : ∀ i j, H.Adj i j ↔ (f i)⁻¹ * f j ∈ T) (v w : Word n) (i j : W) :
    (linked (fun _ => f.trans e) H).Adj (v,i) (w,j) ↔
      (label f e (v,i))⁻¹ * label f e (w,j) ∈ steps (shifts e) (axis (e 1)) T := by
  change _ ↔ (pair (shifts e) ((binaryCube n).label v) (f i))⁻¹ *
    pair (shifts e) ((binaryCube n).label w) (f j) ∈ steps (shifts e) (axis (e 1)) T
  rw [same_order,edge,at_one,encode,(binaryCube n).label.apply_eq_iff_eq,
    (binaryCube n).label.apply_eq_iff_eq,f.apply_eq_iff_eq,localStep]; rfl

def tableModel (f : W ≃ B) (e : B ≃ Fin n) (T : Finset B) (h : 1 ∉ T)
    (localStep : ∀ i j, H.Adj i j ↔ (f i)⁻¹ * f j ∈ T) :
    Model (linked (fun _ => f.trans e) H).Adj ((Fin n → Z 2) ⋊[shifts e] B) where
  steps := combined (shifts e) (axis (e 1)) T (axis_ne _) h
  label := label f e
  step p q := direct f e T localStep p.1 q.1 p.2 q.2

theorem ccc_steps (m : ℕ) (v w : Word (m+3)) (i j : Fin (m+3)) :
    (CCC m).Adj (v,i) (w,j) ↔
      (label ofAdd ofAdd.symm (v,i))⁻¹ * label ofAdd ofAdd.symm (w,j) ∈
        cyclicSteps ({1} : Finset (Fin (m+3))) :=
  direct ofAdd ofAdd.symm _ (both m).step v w i j

theorem ccc_three (m : ℕ) :
    cyclicSteps ({1} : Finset (Fin (m+3))) =
      {inl (axis 0), inr (ofAdd 1), inr (ofAdd (-1))} := by
  ext z
  simp only [cyclicSteps,steps,mem_insert,mem_image,addSteps,Circulant.steps,mem_union,
    mem_map,Function.Embedding.coeFn_mk,mem_singleton]
  simp [or_and_right,exists_or,eq_comm]

end Network

end CubeRoutes

end
end Xu
