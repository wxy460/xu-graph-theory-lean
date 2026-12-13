import XuGraph.Chapter06.Simultaneous

namespace Xu.KempeAudit.Heawood

set_option maxHeartbeats 5400000
set_option maxRecDepth 8000

abbrev V := Fin 25
abbrev E := Fin 69

def edges : E → V × V :=
  fun i => ([(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,5),(2,3),
    (3,4),(4,5),(6,23),(6,24),(6,2),(6,5),(6,7),(6,8),
    (6,11),(7,8),(7,9),(7,10),(7,11),(8,5),(8,9),(8,12),
    (9,10),(9,12),(9,13),(10,11),(10,13),(10,14),(11,2),(11,14),
    (12,5),(12,1),(12,13),(13,1),(13,14),(14,1),(14,2),(15,4),
    (15,17),(15,16),(15,19),(15,20),(16,4),(16,3),(16,18),(16,20),
    (17,4),(17,19),(17,21),(17,23),(18,3),(18,20),(18,22),(18,24),
    (19,21),(19,20),(19,22),(20,22),(21,22),(21,23),(21,24),(22,24),
    (23,24),(23,4),(23,5),(24,2),(24,3)] : List (V × V)).get i

def points : V → Grid.Point :=
  fun i => ([(2626,2755),(2624,2390),(3758,2474),(3464,3035),(1788,3037),(1508,2480),(2626,6),(2625,1370),
    (2060,1727),(2444,1728),(2817,1735),(3196,1727),(2253,2104),(2624,2095),(3001,2098),(2250,3425),
    (2998,3422),(1515,3601),(3755,3608),(2245,3890),(3004,3887),(1512,4264),(3755,4260),(6,4544),
    (5245,4537)] : List Grid.Point).get i

def trial : Trial V E where
  edges := edges
  points := points
  u := 0
  a := 1
  b := 2
  d := 3
  r := 4
  s := 5
  conflict := 11
  initial := fun i => ([0,1,0,1,3,2,3,0,
    1,3,1,2,0,2,3,1,
    0,2,3,3,2,1,0,0,
    2] : List (Fin 4)).get i
  first := fun i => ([0,3,0,1,3,2,1,0,
    3,1,3,2,0,2,1,1,
    0,2,3,3,2,1,0,0,
    2] : List (Fin 4)).get i
  both := fun i => ([0,3,0,2,3,2,1,0,
    3,1,3,2,0,2,1,2,
    0,1,3,3,1,2,0,0,
    1] : List (Fin 4)).get i
  second := fun i => ([0,3,0,2,3,1,2,0,
    3,2,3,1,0,1,2,2,
    0,1,3,3,1,2,0,0,
    1] : List (Fin 4)).get i
  final := fun i => ([1,0,2,0,2,3,0,2,
    1,3,0,1,2,1,3,0,
    1,3,2,1,3,2,0,1,
    3] : List (Fin 4)).get i
  br := [58,54,46,25,44,18,65,14,10,38,12]
  bs := [34,32,47,66,51,59,64,63,20,67,30]
  ar := [15,22,24,29,37]
  ds := [43,40,50,62,68]
  fresh := [26,43,36,40,31,50,16,13,62,11,68]

theorem geometry : Grid.test edges points := by decide +kernel

theorem neighbors : trial.Ring := by decide +kernel

theorem chains : trial.Chains := by
  unfold Trial.Chains Valid member
  repeat' first | apply And.intro | decide +kernel

theorem changes : trial.Changes := by
  unfold Trial.Changes Valid member Partial
  repeat' first | apply And.intro | decide +kernel

theorem failure : trial.Obstruction := trial.obstruction geometry neighbors chains changes

theorem recompute : trial.neighbors.map trial.second = [3,0,2,3,1] := by decide +kernel

end Xu.KempeAudit.Heawood
