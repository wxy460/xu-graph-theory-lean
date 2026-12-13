import XuGraph.Chapter06.Simultaneous

namespace Xu.KempeAudit.Fritsch

set_option maxHeartbeats 5400000
set_option maxRecDepth 8000

abbrev V := Fin 9
abbrev E := Fin 21

def edges : E → V × V :=
  fun i => ([(0,1),(0,2),(0,3),(0,4),(0,7),(1,2),(1,3),(1,5),
    (1,8),(2,6),(2,7),(2,8),(3,4),(3,5),(4,5),(4,6),
    (4,7),(5,6),(5,8),(6,7),(6,8)] : List (V × V)).get i

def points : V → Grid.Point :=
  fun i => ([(3,6),(1311,10),(665,1312),(657,194),(475,381),(845,376),(663,570),(533,759),
    (792,757)] : List Grid.Point).get i

def trial : Trial V E where
  edges := edges
  points := points
  u := 2
  a := 0
  b := 1
  d := 8
  r := 6
  s := 7
  conflict := 13
  initial := fun i => ([1,0,0,3,0,2,3,2,
    1] : List (Fin 4)).get i
  first := fun i => ([3,0,0,1,0,2,3,2,
    1] : List (Fin 4)).get i
  both := fun i => ([3,0,0,1,0,1,3,2,
    2] : List (Fin 4)).get i
  second := fun i => ([3,0,0,2,0,1,3,2,
    2] : List (Fin 4)).get i
  final := fun i => ([0,2,1,3,1,0,2,3,
    3] : List (Fin 4)).get i
  br := [15,12,6]
  bs := [16,14,7]
  ar := [2]
  ds := [18]
  fresh := [13,18]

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

end Xu.KempeAudit.Fritsch
