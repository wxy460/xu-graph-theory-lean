import XuGraph.Chapter06.PlaneThree
import XuGraph.Chapter03.NeighborCycles
import XuGraph.Chapter03.GridDrawing
import XuGraph.Chapter03.HalfBridges

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace Grid.Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

def segment : Fin 1 → Fin 2 × Fin 2 := fun _ => (0,1)
def pair : Fin 2 → Point := ![(0,0),(1,0)]
theorem line : test segment pair := by decide +kernel

theorem two : UGraph.Triangulation (drawing line) ∧ (graph segment).chi ≤ 3 ∧
    ¬ (graph segment).EvenGraph := by
  have c : ∀ x y : Fin 2, x ≠ y → s(x,y) = s((0 : Fin 2),1) := by decide +kernel
  have l : (graph segment).Loopless := (simple line).1
  refine ⟨⟨simple line,(straight line).planar,fun x y n z => (z ⟨0,(c x y n).symm⟩).elim⟩,
    l.chi_le.mpr ⟨fun x => x.castSucc,fun _ _ h v => l.ne h (Fin.castSucc_injective _ v)⟩,?_⟩
  intro h
  have u := h 0
  rw [show (graph segment).degree 0 = 1 by decide +kernel] at u
  simp at u

def arcs (i : Fin 27) : Fin 18 × Fin 18 :=
  ([(0,1), (2,8), (8,1), (2,3), (0,3), (0,4), (5,1), (2,6), (7,3), (5,4), (5,6), (7,6), (7,4), (9,10), (11,17), (17,10), (11,12), (9,12), (9,13), (14,10), (11,15), (16,12), (14,13), (14,15), (16,15), (16,13), (8,17)] : List (Fin 18 × Fin 18)).get i

def points (i : Fin 18) : Point :=
  ([(-26,-12), (-7,-11), (-6,10), (-28,11), (-22,-4), (-11,-6), (-12,6), (-21,5), (-4,0), (26,-12), (7,-11), (6,10), (28,11), (22,-4), (11,-6), (12,6), (21,5), (4,0)] : List Point).get i

theorem valid : test arcs points := by decide +kernel

def cubes : DGraph (Fin 18) (Fin 27) := ⟨inferInstance,arcs⟩

def plane : cubes.underlying.PlaneGraph := drawing valid

def tour : List (Fin 27 × Fin 18) :=
  [(0,1),(2,8),(1,2),(3,3),(8,7),(11,6),(10,5),(9,4),(9,5),(10,6),(11,7),(8,3),(3,2),(1,8),(26,17),(14,11),(16,12),(17,9),(13,10),(19,14),(22,13),(25,16),(24,15),(24,16),(25,13),(22,14),(19,10),(13,9),(17,12),(16,11),(14,17),(26,8),(2,1),(0,0)]

theorem connected : cubes.underlying.Connected :=
  Rim.connected_check _ 0 tour (by decide +kernel) (by decide +kernel)

theorem regions : plane.faceCount = 11 := by
  have e := plane.euler connected
  rw [show cubes.underlying.order = 18 by decide,show cubes.underlying.size = 27 by decide] at e
  omega

theorem regular : cubes.underlying.Cubic := by
  change ∀ x, (graph arcs).degree x = 3
  decide +kernel

theorem middle : cubes.underlying.Bridge 26 := by
  apply (plane.bridge_single).mpr
  refine ⟨{x | x.val < 9},fun e => ?_⟩
  rw [cubes.underlying.sides (show cubes.underlying.ends e = s((arcs e).1,(arcs e).2) from rfl),
    mem_singleton,Set.mem_setOf_eq,Set.mem_setOf_eq]
  revert e
  decide +kernel

def amount (e : Fin 27) : ℤ := if e = 26 then 0 else 1

theorem residue : cubes.ModFlow 3 amount := by
  rw [DGraph.mod_iff]
  decide +kernel

theorem example_cubic : cubes.underlying.Simple ∧ cubes.underlying.Cubic ∧
    plane.faceChi ≤ 3 ∧ ¬∀ U, Even (plane.faceDegree U) := by
  have b := residue.color_faces (by decide) plane (by
    intro i h
    by_cases j : i = 26
    · exact j.symm ▸ middle
    norm_num [amount,j] at h)
  exact ⟨simple valid,regular,b,fun a => (plane.cubic_faces regular).mpr a |>.1 26 <| middle⟩

end Grid.Flow

end
end Xu
