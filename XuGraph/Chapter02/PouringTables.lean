import XuGraph.Chapter02.Pouring

namespace Xu.Pouring
open StateSearch

namespace TwelveFive

def schedule : List (State × ℕ) :=
  [((12,0,0),0),((3,9,0),1),((7,0,5),1),((0,9,3),2),((3,4,5),2),
   ((0,7,5),2),((7,5,0),2),((9,0,3),3),((8,4,0),3),((5,7,0),3),
   ((2,5,5),3),((9,3,0),4),((8,0,4),4),((5,2,5),4),((2,9,1),4),
   ((4,3,5),5),((0,8,4),5),((10,2,0),5),((11,0,1),5),((4,8,0),6),
   ((10,0,2),6),((11,1,0),6),((1,9,2),7),((6,1,5),7),((1,6,5),8),
   ((6,6,0),8)]

set_option maxHeartbeats 8000000 in
theorem checked : Certificate (pour 12 9 5) (initial 12) schedule := by
  unfold Certificate
  decide +kernel

theorem reachable_states (s : State) :
    Possible 12 9 5 s ↔ s ∈ schedule.map Prod.fst := by
  rw [Possible,reachable _ checked,List.mem_map]
  constructor
  · rintro ⟨n,m⟩
    exact ⟨_,m,rfl⟩
  rintro ⟨⟨v,n⟩,m,rfl⟩
  exact ⟨n,m⟩

theorem count : (schedule.map Prod.fst).Nodup ∧ schedule.length = 26 := by decide +kernel

def solution : List State :=
  [(7,0,5),(7,5,0),(2,5,5),(2,9,1),(11,0,1),(11,1,0),(6,1,5),(6,6,0)]

theorem route : ∃ p : Chain (transition (pour 12 9 5)) (initial 12) (6,6,0),
    p.vertices = initial 12 :: solution ∧ p.Shortest :=
  optimal _ checked _ (by decide +kernel) (by decide +kernel)

theorem steps : distance (pour 12 9 5) (initial 12) (6,6,0) = 8 :=
  exact_distance _ checked (n := 8) (by decide +kernel)

theorem split : CanSplit 12 9 5 := by
  refine ⟨(6,6,0),by unfold Halves;decide,(reachable_states _).mpr (by decide +kernel)⟩

theorem fewest (s : State) (h : Halves s) (p : Chain (transition (pour 12 9 5)) (initial 12) s) :
    8 ≤ p.length := by
  obtain ⟨k,m,b⟩ := lower _ checked p checked.1
  have min : ∀ a ∈ schedule, Halves a.1 → 8 ≤ a.2 := by
    unfold Halves
    decide +kernel
  exact (show 8 ≤ k from min (s,k) m h).trans (by simpa using b)

end TwelveFive

namespace TwelveSeven

def schedule : List (State × ℕ) :=
  [((12,0,0),0),((3,9,0),1),((5,0,7),1),((0,9,3),2),((3,2,7),2),
   ((0,5,7),2),((5,7,0),2),((9,0,3),3),((10,2,0),3),((7,5,0),3),
   ((0,7,5),3),((9,3,0),4),((10,0,2),4),((7,0,5),4),((2,3,7),5),
   ((1,9,2),5),((2,9,1),6),((1,4,7),6),((11,0,1),7),((8,4,0),7),
   ((11,1,0),8),((8,0,4),8),((4,1,7),9),((0,8,4),9),((4,8,0),10)]

set_option maxHeartbeats 8000000 in
theorem checked : Certificate (pour 12 9 7) (initial 12) schedule := by
  unfold Certificate
  decide +kernel

theorem reachable_states (s : State) :
    Possible 12 9 7 s ↔ s ∈ schedule.map Prod.fst := by
  rw [Possible,reachable _ checked,List.mem_map]
  constructor
  · rintro ⟨n,m⟩
    exact ⟨_,m,rfl⟩
  rintro ⟨⟨v,n⟩,m,rfl⟩
  exact ⟨n,m⟩

theorem count : (schedule.map Prod.fst).Nodup ∧ schedule.length = 25 := by decide +kernel

theorem cannot_split : ¬ CanSplit 12 9 7 := by
  apply impossible _ checked (goal := Halves)
  unfold Halves
  decide +kernel

theorem missing :
    (boundaryStates 12 9 7).filter (fun v => decide (v ∉ schedule.map Prod.fst)) =
      [(6,0,6),(6,6,0),(0,6,6)] := by decide +kernel

end TwelveSeven

namespace EightThree

def schedule : List (State × ℕ) :=
  [((8,0,0),0),((3,5,0),1),((5,0,3),1),((0,5,3),2),((3,2,3),2),
   ((5,3,0),2),((6,2,0),3),((2,3,3),3),((6,0,2),4),((2,5,1),4),
   ((1,5,2),5),((7,0,1),5),((1,4,3),6),((7,1,0),6),((4,4,0),7),
   ((4,1,3),7)]

set_option maxHeartbeats 8000000 in
theorem checked : Certificate (pour 8 5 3) (initial 8) schedule := by
  unfold Certificate
  decide +kernel

theorem reachable_states (s : State) :
    Possible 8 5 3 s ↔ s ∈ schedule.map Prod.fst := by
  rw [Possible,reachable _ checked,List.mem_map]
  constructor
  · rintro ⟨n,m⟩
    exact ⟨_,m,rfl⟩
  rintro ⟨⟨v,n⟩,m,rfl⟩
  exact ⟨n,m⟩

theorem count : (schedule.map Prod.fst).Nodup ∧ schedule.length = 16 := by decide +kernel

def solution : List State :=
  [(3,5,0),(3,2,3),(6,2,0),(6,0,2),(1,5,2),(1,4,3),(4,4,0)]

theorem route : ∃ p : Chain (transition (pour 8 5 3)) (initial 8) (4,4,0),
    p.vertices = initial 8 :: solution ∧ p.Shortest :=
  optimal _ checked _ (by decide +kernel) (by decide +kernel)

theorem steps : distance (pour 8 5 3) (initial 8) (4,4,0) = 7 :=
  exact_distance _ checked (n := 7) (by decide +kernel)

theorem split : CanSplit 8 5 3 := by
  refine ⟨(4,4,0),by unfold Halves;decide,(reachable_states _).mpr (by decide +kernel)⟩

theorem fewest (s : State) (h : Halves s) (p : Chain (transition (pour 8 5 3)) (initial 8) s) :
    7 ≤ p.length := by
  obtain ⟨k,m,b⟩ := lower _ checked p checked.1
  have min : ∀ a ∈ schedule, Halves a.1 → 7 ≤ a.2 := by
    unfold Halves
    decide +kernel
  exact (show 7 ≤ k from min (s,k) m h).trans (by simpa using b)

end EightThree

namespace EightSeven

def schedule : List (State × ℕ) :=
  [((8,0,0),0),((3,5,0),1),((1,0,7),1),((0,5,3),2),((3,0,5),2),
   ((0,1,7),2),((1,5,2),2),((5,0,3),3),((0,3,5),3),((7,1,0),3),
   ((6,0,2),3),((5,3,0),4),((7,0,1),4),((6,2,0),4),((2,5,1),5),
   ((0,2,6),5),((2,0,6),6)]

set_option maxHeartbeats 8000000 in
theorem checked : Certificate (pour 8 5 7) (initial 8) schedule := by
  unfold Certificate
  decide +kernel

theorem reachable_states (s : State) :
    Possible 8 5 7 s ↔ s ∈ schedule.map Prod.fst := by
  rw [Possible,reachable _ checked,List.mem_map]
  constructor
  · rintro ⟨n,m⟩
    exact ⟨_,m,rfl⟩
  rintro ⟨⟨v,n⟩,m,rfl⟩
  exact ⟨n,m⟩

theorem count : (schedule.map Prod.fst).Nodup ∧ schedule.length = 17 := by decide +kernel

theorem cannot_split : ¬ CanSplit 8 5 7 := by
  apply impossible _ checked (goal := Halves)
  unfold Halves
  decide +kernel

theorem missing :
    (boundaryStates 8 5 7).filter (fun v => decide (v ∉ schedule.map Prod.fst)) =
      [(4,0,4),(4,4,0),(0,4,4)] := by decide +kernel

end EightSeven

end Xu.Pouring
