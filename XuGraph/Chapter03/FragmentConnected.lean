import XuGraph.Chapter03.GridAugmented
import XuGraph.Chapter03.GridFragment
import XuGraph.Chapter03.NeighborCycles

namespace Xu.Grid
set_option maxHeartbeats 16000000
set_option maxRecDepth 22000

def fragmentTour : List (Fin 21 × Fin 15) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(10,9),(11,10),(12,11),(13,12),(14,13),(15,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(7,7),(6,6),(5,5),(4,4),(3,3),(2,2),(1,1),(0,0)]

theorem fragmentConnected : (graph fragmentE).Connected :=
  Rim.connected_check _ 0 fragmentTour (by decide +kernel) (by decide +kernel)

def augmentedTour : List (Fin 22 × Fin 15) :=
  [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7),(7,8),(10,9),(11,10),(12,11),(13,12),(14,13),(15,14),(15,13),(14,12),(13,11),(12,10),(11,9),(10,8),(7,7),(6,6),(5,5),(4,4),(3,3),(2,2),(1,1),(0,0)]

theorem augmentedConnected : (graph augmentedE).Connected :=
  Rim.connected_check _ 0 augmentedTour (by decide +kernel) (by decide +kernel)

end Xu.Grid
