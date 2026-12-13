import XuGraph.Chapter07.CayleyFamily
import XuGraph.Chapter07.CayleyCyclic
import XuGraph.Chapter07.BoxCube
import XuGraph.Chapter07.CubeEdgeCycles

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
variable {Γ Λ : Type*} [Group Γ] [Group Λ] {x y z : Γ} {S T : Finset Γ} {m n : ℕ}

namespace Direct

open Multiplicative

abbrev Z (m : ℕ) := Multiplicative (Fin m)

def unitTwo : Generators (Z 2) where
  carrier := {ofAdd (1 : Fin 2)}
  nonempty := Set.singleton_nonempty _
  excludes := fun e => (by decide : (0 : Fin 2) ≠ 1) (ofAdd.injective e)

def oneBit : Model (fun x y : Bool => x ≠ y) (Z 2) where
  steps := unitTwo
  label := finTwoEquiv.symm.trans ofAdd
  step x y := by
    change x ≠ y ↔ -finTwoEquiv.symm x+finTwoEquiv.symm y = 1
    revert x y
    decide +kernel

theorem differs (x y : Fin n → Bool) :
    (cube n).Adj x y ↔ cartesian (fun _ (b c : Bool) => b ≠ c) x y := by
  change #{i | x i ≠ y i} = 1 ↔ _
  rw [card_eq_one]
  constructor
  · rintro ⟨i,h⟩
    have r (j : Fin n) : x j ≠ y j ↔ j = i := by
      have t := Finset.ext_iff.mp h j
      simpa using t
    exact ⟨i,(r i).mpr rfl,fun j e => not_not.mp (e ∘ (r j).mp)⟩
  rintro ⟨i,h,t⟩
  refine ⟨i,?_⟩
  ext j
  simp only [mem_filter,mem_univ,true_and,mem_singleton]
  exact ⟨fun a => Classical.byContradiction fun d => a (t j d),fun e => e.symm ▸ h⟩

variable (n : ℕ) [NeZero n]

def binaryCube : Model (cube n).Adj (Fin n → Z 2) where
  label := (family (ι := Fin n) (fun _ => oneBit)).label
  steps := axes (ι := Fin n) fun _ => unitTwo
  step x y := (differs x y).trans ((family (ι := Fin n) (fun _ => oneBit)).step x y)

theorem vectors :
    (binaryCube n).steps.carrier = Set.range (fun i : Fin n =>
      Pi.mulSingle (M := fun _ => Z 2) i (ofAdd (1 : Fin 2))) := by
  change (axes (ι := Fin n) fun _ => unitTwo).carrier = _
  rw [union]
  ext z
  simp [unitTwo]

omit [NeZero n] in
theorem involutive (z : Fin n → Z 2) : z⁻¹ = z := by
  funext i
  exact (by decide +kernel : ∀ x : Fin 2, -x = x) (z i).toAdd |> congrArg ofAdd

theorem network : HasModel (cube n).Adj ∧ PointTransitive (cube n).Adj ∧
    (cube n).IsRegularOfDegree n ∧ (cube n).IsBipartiteWith (evenWords n) (oddWords n) ∧
    Chain.VertexEvenPancyclic (CubeRoutes.graph n).step ∧
    (cube n).ediam = n ∧ (CubeRoutes.graph n).vertexConnectivity = n ∧
    (CubeRoutes.graph n).edgeConnectivity = n :=
  ⟨⟨_,_,⟨binaryCube n⟩⟩,(binaryCube n).transitive,cube_regular n,cube_bipartite n,
    Cube.vertex_even_pancyclic n,cube_diameter n,Boxes.cube_connectivity n (NeZero.pos n)⟩

end Direct

end Cayley

end
end Xu
