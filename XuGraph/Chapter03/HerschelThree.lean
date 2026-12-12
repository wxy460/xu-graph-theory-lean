import XuGraph.Chapter03.BookGrids
import XuGraph.Chapter03.NeighborCycles

namespace Xu.Grid
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

def herschelTour : List (Fin 18 × Fin 11) :=
  [(0,5),(1,1),(4,6),(5,4),(11,8),(10,2),(16,10),(16,2),(7,7),(8,3),(14,9),(14,3),(8,7),(7,2),(10,8),(11,4),(5,6),(4,1),(1,5),(0,0)]

theorem herschelConnected : (graph herschelE).Connected :=
  Rim.connected_check _ 0 herschelTour (by decide +kernel) (by decide +kernel)

def herschelNeighbors (v : Fin 11) : Fin 11 × List (Fin 18 × Fin 11) :=
  ([(5,[(1,1),(4,6),(5,4),(11,8),(10,2),(7,7),(8,3),(2,5)]),
    (10,[(17,4),(5,6),(3,0),(0,5),(2,3),(14,9),(13,2),(16,10)]),
    (8,[(9,0),(6,7),(8,3),(14,9),(12,1),(15,10),(17,4),(11,8)]),
    (9,[(12,1),(1,5),(0,0),(6,7),(7,2),(13,9)]),
    (8,[(9,0),(3,6),(4,1),(15,10),(16,2),(10,8)]),
    (1,[(4,6),(3,0),(6,7),(8,3),(14,9),(12,1)]),
    (4,[(11,8),(9,0),(0,5),(1,1),(15,10),(17,4)]),
    (3,[(2,5),(0,0),(9,8),(10,2),(13,9),(14,3)]),
    (2,[(7,7),(6,0),(3,6),(5,4),(17,10),(16,2)]),
    (2,[(16,10),(15,1),(1,5),(2,3),(8,7),(7,2)]),
    (4,[(5,6),(4,1),(12,9),(13,2),(10,8),(11,4)])] : List (Fin 11 × List (Fin 18 × Fin 11))).get v

theorem herschelThree : (graph herschelE).ThreeConnected := by
  apply Rim.three_check _ herschelPlanar.1 (by decide) herschelConnected herschelNeighbors
  decide +kernel

end Xu.Grid
