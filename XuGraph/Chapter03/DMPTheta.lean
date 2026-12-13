import XuGraph.Chapter03.DMPRun
import XuGraph.Chapter03.DMPFaces

namespace Xu.DMP
open UGraph
set_option maxHeartbeats 3000000

def thetaE : Fin 6 → Fin 5 × Fin 5 := ![(0,1),(1,2),(2,3),(3,0),(0,4),(4,2)]
def thetaFull : Fin 7 → Fin 5 × Fin 5 := ![(0,1),(1,2),(2,3),(3,0),(0,4),(4,2),(0,2)]
def thetaP : Fin 5 → Grid.Point := ![(0,0),(5,6),(10,0),(4,-5),(3,1)]
def theta : Input := ⟨edgeList thetaFull,[0,1,2,3],[([0,4,2],0)]⟩
abbrev H := Grid.graph thetaE

theorem theta_grid : Grid.test thetaFull thetaP := by decide +kernel
theorem theta_partial : Grid.test thetaE thetaP := by decide +kernel

theorem theta_run : theta.finalStage.map Stage.branches =
    some [⟨[(0,2)],[0,2],[0,1,2]⟩] := by decide +kernel

theorem theta_connected : H.Connected := by
  have k : ∀ x y, H.Adj x y ∨ ∃ z, H.Adj x z ∧ H.Adj z y := by
    unfold Adj
    decide +kernel
  intro x y
  rcases k x y with p|⟨z,a,b⟩
  · exact .single p
  exact .tail (.single a) b

theorem three_faces (R : H.PlaneGraph) :
    R.faceCount = 3 ∧ ∀ U : R.Face, R.touches U 0 ∧ R.touches U 2 := by
  have n : R.faceCount = 3 := by
    have h := R.euler theta_connected
    change 5 + R.faceCount = 6 + 2 at h
    omega
  refine ⟨n,fun U => ?_⟩
  classical
  obtain ⟨C,m,h⟩ := R.boundary_cycle (by omega) U
  have p : ∀ S : Finset (Fin 6), S.Nonempty → H.EvenOn S →
      (∃ e ∈ S, H.Inc e 0) ∧ (∃ e ∈ S, H.Inc e 2) := by
    unfold EvenOn Inc
    decide +kernel
  obtain ⟨⟨e,l,a⟩,f,k,b⟩ := p C h.nonempty (H.cycle_degree h).1
  exact ⟨R.touches_of_inc (Set.mem_toFinset.mp (m l)) a,
    R.touches_of_inc (Set.mem_toFinset.mp (m k)) b⟩

end Xu.DMP
