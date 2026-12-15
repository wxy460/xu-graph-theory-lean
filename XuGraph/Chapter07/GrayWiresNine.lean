import XuGraph.Chapter07.GrayWiring

namespace Xu
open Finset
open scoped Classical
section
namespace Flags.Cubic
set_option maxHeartbeats 1600000

def wires0 : Wiring (Fin 4) 1 1 where
  letter := ![.bond 0 0 true,.east 0 false,.west 0 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 4 → Fin 4 × Fin 4 :=
      if s then ![(2,3),(1,1),(0,3),(0,2)]
      else ![(1,3),(0,3),(2,2),(0,1)]
    if t then (a i).2 else (a i).1
  tree := [(0,0)]

theorem wires0_sound : wires0.Sound (OneCell 2) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires1 : Wiring (Fin 5) 1 1 where
  letter := ![.east 0 false,.east 0 true,.west 0 false,.west 0 true,.bond 0 0 false]
  along s i t :=
    let a : Fin 5 → Fin 5 × Fin 5 :=
      if s then ![(0,0),(1,1),(3,4),(2,4),(2,3)]
      else ![(1,4),(0,4),(2,2),(3,3),(0,1)]
    if t then (a i).2 else (a i).1
  tree := [(0,0)]

theorem wires1_sound : wires1.Sound (OneCell 1) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires2 : Wiring (Fin 7) 2 1 where
  letter := ![.east 0 false,.east 0 true,.east 1 false,.east 1 true,.west 0 false,.bond 1 0 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 7 → Fin 7 × Fin 7 :=
      if s then ![(0,0),(1,1),(2,2),(3,3),(5,6),(4,6),(4,5)]
      else ![(1,6),(0,6),(3,5),(2,5),(4,4),(2,3),(0,1)]
    if t then (a i).2 else (a i).1
  tree := [(1,0),(0,0)]

theorem wires2_sound : wires2.Sound (Fork) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires3 : Wiring (Fin 7) 2 2 where
  letter := ![.bond 0 0 true,.bond 1 1 true,.east 1 false,.west 0 false,.bond 1 1 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 7 → Fin 7 × Fin 7 :=
      if s then ![(3,6),(4,5),(2,2),(0,6),(1,5),(1,4),(0,3)]
      else ![(5,6),(2,4),(1,4),(3,3),(1,2),(0,6),(0,5)]
    if t then (a i).2 else (a i).1
  tree := [(1,1),(0,1),(0,0)]

theorem wires3_sound : wires3.Sound (Box 2 1 0 2) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires4 : Wiring (Fin 7) 2 2 where
  letter := ![.bond 0 0 true,.bond 1 1 false,.east 1 false,.west 1 false,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 7 → Fin 7 × Fin 7 :=
      if s then ![(4,6),(3,5),(2,2),(1,5),(0,6),(1,3),(0,4)]
      else ![(5,6),(2,4),(1,4),(3,3),(1,2),(0,6),(0,5)]
    if t then (a i).2 else (a i).1
  tree := [(1,0),(0,1),(0,0)]

theorem wires4_sound : wires4.Sound (Box 2 1 1 1) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires5 : Wiring (Fin 8) 2 2 where
  letter := ![.bond 1 1 false,.east 0 false,.east 1 false,.west 0 false,.west 1 false,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 8 → Fin 8 × Fin 8 :=
      if s then ![(4,6),(1,1),(2,2),(5,7),(0,6),(3,7),(0,4),(3,5)]
      else ![(2,5),(6,7),(0,5),(3,3),(4,4),(0,2),(1,7),(1,6)]
    if t then (a i).2 else (a i).1
  tree := [(1,0),(0,1),(0,0)]

theorem wires5_sound : wires5.Sound (Box 1 1 1 1) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires6 : Wiring (Fin 8) 2 2 where
  letter := ![.bond 0 0 true,.east 1 false,.east 1 true,.west 0 false,.west 1 false,.bond 1 1 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 8 → Fin 8 × Fin 8 :=
      if s then ![(3,7),(1,1),(2,2),(0,7),(5,6),(4,6),(4,5),(0,3)]
      else ![(6,7),(2,5),(1,5),(3,3),(4,4),(1,2),(0,7),(0,6)]
    if t then (a i).2 else (a i).1
  tree := [(1,1),(0,1),(0,0)]

theorem wires6_sound : wires6.Sound (Box 2 1 0 1) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires7 : Wiring (Fin 8) 2 2 where
  letter := ![.bond 0 0 true,.east 1 false,.east 1 true,.west 1 false,.west 1 true,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 8 → Fin 8 × Fin 8 :=
      if s then ![(5,7),(1,1),(2,2),(4,6),(3,6),(0,7),(3,4),(0,5)]
      else ![(6,7),(2,5),(1,5),(3,3),(4,4),(1,2),(0,7),(0,6)]
    if t then (a i).2 else (a i).1
  tree := [(1,0),(0,1),(0,0)]

theorem wires7_sound : wires7.Sound (Box 2 1 1 0) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

end Flags.Cubic

end
end Xu
