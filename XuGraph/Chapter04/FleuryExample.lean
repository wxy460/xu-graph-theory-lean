import XuGraph.Chapter04.FleurySearch

namespace Xu.Exercise461
open Finset
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def D : DGraph (Fin 6) (Fin 12) :=
  ⟨inferInstance,fun i => #v[(0,1),(0,2),(0,3),(0,4),(1,3),(1,4),
    (1,5),(2,3),(2,4),(2,5),(3,5),(4,5)][i]⟩

def tour := D.fleury (List.finRange 12) 0

theorem euler : D.underlying.Eulerian := by
  apply D.underlying.euler_iff.mpr
  have reachable : ∀ x : Fin 6, D.hasDetour (List.finRange 12) univ 0 x = true :=
    by decide +kernel
  have con : ∀ x : Fin 6, D.underlying.related.r 0 x := by
    intro x
    have r := (D.detour_spec _ (by simp) _ _ _).mp (reachable x)
    exact Relation.ReflTransGen.mono (r := (D.underlying.onEdges univ).Adj)
      (p := D.underlying.Adj) (fun _ _ ⟨i,a⟩ => ⟨i.val,a⟩) r
  have deg : ∀ v, D.underlying.degree v = 4 := by decide +kernel
  exact ⟨fun u v => D.underlying.related.trans (D.underlying.related.symm (con u)) (con v),
    fun v => by rw [deg];decide⟩

theorem order : tour = [(0,false),(4,false),(2,true),(1,false),(7,false),(10,false),
    (6,true),(5,false),(8,true),(9,false),(11,true),(3,true)] := by decide +kernel

theorem result : ∃ p : D.Walk 0 0, p.edges = [0,4,2,1,7,10,6,5,8,9,11,3] ∧
    D.underlying.FollowsFleury univ p ∧ p.EulerCircuit := by
  have a := D.fleury_euler (List.finRange 12) (by simp) euler 0
  rw [← show tour = D.fleury (List.finRange 12) 0 from rfl,order] at a
  exact a

def lastFour : Finset (Fin 12) := {3,8,9,11}

theorem skipped : D.underlying.AtBridge lastFour 3 ∧ ¬ D.underlying.AtBridge lastFour 8 := by
  have test : D.hasDetour (List.finRange 12) (lastFour.erase 3) 4 0 = false ∧
      D.hasDetour (List.finRange 12) (lastFour.erase 8) 4 2 = true := by decide +kernel
  constructor
  · by_contra b
    have t := (D.underlying.detour_iff (x := 4) (y := 0) (by decide : 3 ∈ lastFour)
      (by decide +kernel)).mp b
    exact Bool.false_ne_true (test.1.symm.trans ((D.detour_spec _ (by simp) _ _ _).mpr t))
  exact (D.underlying.detour_iff (x := 4) (y := 2) (by decide : 8 ∈ lastFour)
    (by decide +kernel)).mpr ((D.detour_spec _ (by simp) _ _ _).mp test.2)

end Xu.Exercise461
