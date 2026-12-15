import XuGraph.Chapter07.GrayWiring

namespace Xu
open Finset
open scoped Classical
section
namespace Flags.Cubic
set_option maxHeartbeats 1600000

def wires8 : Wiring (Fin 12) 4 4 where
  letter := ![.bond 1 2 false,.bond 2 1 false,.bond 2 3 false,.bond 3 2 false,.bond 3 3 false,.bond 3 1 false,.bond 2 0 false,.bond 1 3 false,.bond 1 0 false,.bond 0 2 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 12 → Fin 12 × Fin 12 :=
      if s then ![(3,9),(5,10),(4,7),(0,9),(2,7),(1,10),(8,11),(2,4),(6,11),(0,3),(1,5),(6,8)]
      else ![(7,8),(2,6),(1,6),(4,5),(3,5),(3,4),(1,2),(0,8),(0,7),(10,11),(9,11),(9,10)]
    if t then (a i).2 else (a i).1
  tree := [(3,1),(2,0),(1,3),(1,0),(0,2),(0,1),(0,0)]

theorem wires8_sound : wires8.Sound (grid0) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires9 : Wiring (Fin 12) 4 4 where
  letter := ![.bond 0 0 true,.bond 2 2 false,.bond 2 3 false,.bond 3 2 false,.bond 3 3 false,.bond 3 1 false,.bond 2 1 false,.bond 1 3 false,.bond 1 2 false,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 12 → Fin 12 × Fin 12 :=
      if s then ![(9,11),(3,8),(4,7),(1,8),(2,7),(6,10),(5,10),(2,4),(1,3),(0,11),(5,6),(0,9)]
      else ![(10,11),(2,6),(1,6),(4,5),(3,5),(3,4),(1,2),(8,9),(7,9),(7,8),(0,11),(0,10)]
    if t then (a i).2 else (a i).1
  tree := [(3,1),(2,1),(1,3),(1,2),(1,0),(0,1),(0,0)]

theorem wires9_sound : wires9.Sound (grid1) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires10 : Wiring (Fin 12) 4 4 where
  letter := ![.bond 0 0 true,.bond 2 2 true,.bond 3 3 true,.bond 2 1 false,.bond 3 1 false,.bond 3 3 false,.bond 1 3 false,.bond 2 2 false,.bond 1 2 false,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 12 → Fin 12 × Fin 12 :=
      if s then ![(9,11),(7,8),(5,6),(4,10),(3,10),(2,6),(2,5),(1,8),(1,7),(0,11),(3,4),(0,9)]
      else ![(10,11),(3,7),(4,5),(1,7),(2,5),(2,4),(8,9),(1,3),(6,9),(6,8),(0,11),(0,10)]
    if t then (a i).2 else (a i).1
  tree := [(3,3),(1,3),(2,2),(1,2),(1,0),(0,1),(0,0)]

theorem wires10_sound : wires10.Sound (grid2) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires11 : Wiring (Fin 12) 4 4 where
  letter := ![.bond 0 0 true,.bond 1 2 true,.bond 2 1 true,.bond 3 3 true,.bond 3 2 false,.bond 3 3 false,.bond 2 3 false,.bond 1 2 false,.bond 1 0 false,.bond 2 1 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 12 → Fin 12 × Fin 12 :=
      if s then ![(8,11),(4,7),(9,10),(5,6),(1,7),(3,6),(3,5),(1,4),(0,11),(2,10),(2,9),(0,8)]
      else ![(10,11),(7,8),(6,9),(4,5),(3,5),(3,4),(2,9),(1,8),(1,7),(2,6),(0,11),(0,10)]
    if t then (a i).2 else (a i).1
  tree := [(3,3),(2,3),(1,2),(1,0),(2,1),(0,1),(0,0)]

theorem wires11_sound : wires11.Sound (grid3) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires12 : Wiring (Fin 12) 4 4 where
  letter := ![.bond 0 0 true,.bond 2 3 true,.bond 3 2 true,.bond 1 1 false,.bond 3 3 false,.bond 2 3 false,.bond 2 1 false,.bond 3 2 false,.bond 1 2 false,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 12 → Fin 12 × Fin 12 :=
      if s then ![(9,11),(4,5),(7,8),(6,10),(1,5),(1,4),(3,10),(2,8),(2,7),(0,11),(3,6),(0,9)]
      else ![(10,11),(5,6),(4,7),(8,9),(2,7),(1,6),(1,5),(2,4),(3,9),(3,8),(0,11),(0,10)]
    if t then (a i).2 else (a i).1
  tree := [(2,3),(2,1),(3,2),(1,2),(1,0),(0,1),(0,0)]

theorem wires12_sound : wires12.Sound (grid4) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

def wires13 : Wiring (Fin 12) 4 4 where
  letter := ![.bond 0 0 true,.bond 3 3 true,.bond 1 1 false,.bond 2 2 false,.bond 3 2 false,.bond 3 3 false,.bond 2 3 false,.bond 2 1 false,.bond 1 2 false,.bond 1 0 false,.bond 0 1 false,.bond 0 0 false]
  along s i t :=
    let a : Fin 12 → Fin 12 × Fin 12 :=
      if s then ![(9,11),(5,6),(7,10),(4,8),(3,8),(1,6),(1,5),(2,10),(3,4),(0,11),(2,7),(0,9)]
      else ![(10,11),(4,5),(8,9),(6,7),(1,5),(1,4),(3,7),(3,6),(2,9),(2,8),(0,11),(0,10)]
    if t then (a i).2 else (a i).1
  tree := [(3,3),(2,3),(2,1),(1,2),(1,0),(0,1),(0,0)]

theorem wires13_sound : wires13.Sound (grid5) := by
  apply Wiring.sound
  unfold localRule
  decide +kernel

end Flags.Cubic

end
end Xu
