import XuGraph.Chapter06.Simultaneous

namespace Xu.KempeAudit.Soifer

set_option maxHeartbeats 5400000
set_option maxRecDepth 8000

abbrev V := Fin 9
abbrev E := Fin 20

def edges : E → V × V :=
  fun i => ([(0,1),(0,3),(0,4),(0,5),(1,2),(1,4),(1,7),(2,3),
    (2,6),(2,7),(2,8),(3,5),(3,8),(4,5),(4,6),(4,7),
    (5,6),(5,8),(6,7),(6,8)] : List (V × V)).get i

def points : V → Grid.Point :=
  fun i => ([(3,6),(1311,10),(1320,1312),(2,1314),(660,286),(280,656),(663,660),(1033,659),
    (662,1032)] : List Grid.Point).get i

def trial : Trial V E where
  edges := edges
  points := points
  u := 4
  a := 0
  b := 5
  d := 6
  r := 7
  s := 1
  conflict := 12
  initial := fun i => ([1,2,0,3,0,0,1,3,
    2] : List (Fin 4)).get i
  first := fun i => ([3,2,0,1,0,0,1,3,
    2] : List (Fin 4)).get i
  both := fun i => ([3,2,0,1,0,0,2,3,
    1] : List (Fin 4)).get i
  second := fun i => ([3,2,0,2,0,0,2,3,
    1] : List (Fin 4)).get i
  final := fun i => ([0,2,1,3,1,2,3,0,
    0] : List (Fin 4)).get i
  br := [9,7,11]
  bs := [4,10,17]
  ar := [1]
  ds := [19]
  fresh := [12,19]

theorem geometry : Grid.test edges points := by decide +kernel

theorem neighbors : trial.Ring := by decide +kernel

theorem chains : trial.Chains := by
  unfold Trial.Chains Valid member
  repeat' first | apply And.intro | decide +kernel

theorem changes : trial.Changes := by
  unfold Trial.Changes Valid member Partial
  repeat' first | apply And.intro | decide +kernel

theorem failure : trial.Obstruction := trial.obstruction geometry neighbors chains changes

theorem recompute : trial.neighbors.map trial.second = [3,0,2,3,2] := by decide +kernel

end Xu.KempeAudit.Soifer
