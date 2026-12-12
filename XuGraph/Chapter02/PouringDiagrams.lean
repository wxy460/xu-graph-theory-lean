import XuGraph.Chapter02.PouringTables

namespace Xu.Pouring
open StateSearch

def diagram (C : ℕ) (s : State) :=
  (reversible 12 9 C s).filter fun t =>
    decide (¬(s.2.1 = 9 ∧ t.2.1 = 9) ∧ ¬(s.2.2 = C ∧ t.2.2 = C))

theorem transition_inclusion {C : ℕ} {s t : State} (m : t ∈ diagram C s) :
    t ∈ pour 12 9 C s ∧ s ∈ pour 12 9 C t ∧ s ∈ diagram C t := by
  simp [diagram,reversible] at m ⊢
  tauto

theorem distributions : (states 12 9 5).Nodup ∧ (states 12 9 5).length = 57 ∧
    (boundaryStates 12 9 5).length = 26 ∧ (boundaryStates 12 9 7).length = 28 := by
  decide +kernel

theorem inaccessible : Valid 12 9 5 (10,1,1) ∧ ¬ Possible 12 9 5 (10,1,1) := by
  refine ⟨by unfold Valid;decide,fun h => ?_⟩
  exact (by unfold Boundary;decide : ¬ Boundary 9 5 (10,1,1)) (invariant h).2

theorem extra_moves :
    (reversible 12 9 5 (3,9,0)).length = 3 ∧
    (0,9,3) ∈ reversible 12 9 5 (3,9,0) ∧ (0,9,3) ∉ diagram 5 (3,9,0) ∧
    (0,7,5) ∈ reversible 12 9 5 (7,0,5) ∧ (0,7,5) ∉ diagram 5 (7,0,5) ∧
    (∀ s ∈ boundaryStates 12 9 5,
      (reversible 12 9 5 s).length =
        (if s ∈ [(3,9,0),(0,9,3),(7,0,5),(0,7,5)] then 3 else 2)) := by
  decide +kernel

theorem regular : ∀ C ∈ [5,7], ∀ s ∈ boundaryStates 12 9 C,
    (diagram C s).Nodup ∧ (diagram C s).length = 2 ∧
      ∀ t ∈ diagram C s, t ∈ boundaryStates 12 9 C := by
  decide +kernel

def first : List (State × ℕ) :=
  [((12,0,0),0),((3,9,0),1),((7,0,5),1),((3,4,5),2),((7,5,0),2),
   ((8,4,0),3),((2,5,5),3),((8,0,4),4),((2,9,1),4),((0,8,4),5),
   ((11,0,1),5),((4,8,0),6),((11,1,0),6),((4,3,5),7),((6,1,5),7),
   ((9,3,0),8),((6,6,0),8),((9,0,3),9),((1,6,5),9),((0,9,3),10),
   ((1,9,2),10),((0,7,5),11),((10,0,2),11),((5,7,0),12),((10,2,0),12),
   ((5,2,5),13)]

def second : List (State × ℕ) :=
  [((12,0,0),0),((3,9,0),1),((5,0,7),1),((3,2,7),2),((5,7,0),2),
   ((10,2,0),3),((0,7,5),3),((10,0,2),4),((7,0,5),4),((1,9,2),5),
   ((7,5,0),5),((1,4,7),6),((0,5,7),6),((8,4,0),7),((0,9,3),7),
   ((8,0,4),8),((9,0,3),8),((0,8,4),9),((9,3,0),9),((4,8,0),10),
   ((2,3,7),10),((4,1,7),11),((2,9,1),11),((11,1,0),12),((11,0,1),12)]

theorem connected : Certificate (diagram 5) (initial 12) first ∧
    ∀ s ∈ boundaryStates 12 9 5, s ∈ first.map Prod.fst := by
  unfold Certificate
  decide +kernel

theorem eight : distance (diagram 5) (initial 12) (6,6,0) = 8 ∧
    follows (diagram 5) (initial 12) TwelveFive.solution (6,6,0) :=
  ⟨exact_distance _ connected.1 (n := 8) (by decide +kernel),by decide +kernel⟩

def triangle : List State := [(6,0,6),(6,6,0),(0,6,6)]

theorem components : Certificate (diagram 7) (initial 12) second ∧
    ((boundaryStates 12 9 7).filter fun s => decide (s ∉ second.map Prod.fst)) = triangle ∧
    (∀ s ∈ triangle, ∀ t ∈ triangle, t ∈ diagram 7 s ↔ s ≠ t) ∧
    (∀ s ∈ triangle, ∀ t ∈ diagram 7 s, t ∈ triangle) := by
  unfold Certificate
  decide +kernel

end Xu.Pouring
