import XuGraph.Chapter02.StateSearch

namespace Xu.RiverCrossing
open StateSearch

structure Bank where
  ferry : Bool
  wolf : Bool
  goat : Bool
  cabbage : Bool
  deriving DecidableEq

def safe (s : Bank) :=
  s.goat == s.ferry || (s.goat != s.wolf && s.goat != s.cabbage)

def moves (s : Bank) : List Bank :=
  let b := { s with ferry := !s.ferry }
  ([b] ++
    (if s.wolf = s.ferry then [{ b with wolf := !s.wolf }] else []) ++
    (if s.goat = s.ferry then [{ b with goat := !s.goat }] else []) ++
    (if s.cabbage = s.ferry then [{ b with cabbage := !s.cabbage }] else [])).filter safe

def origin : Bank := ⟨false,false,false,false⟩
def goal : Bank := ⟨true,true,true,true⟩
def goatAcross : Bank := ⟨true,false,true,false⟩
def returnAlone : Bank := ⟨false,false,true,false⟩
def wolfAcross : Bank := ⟨true,true,true,false⟩
def cabbageAcross : Bank := ⟨true,false,true,true⟩
def wolfOnly : Bank := ⟨false,true,false,false⟩
def cabbageOnly : Bank := ⟨false,false,false,true⟩
def bothAcross : Bank := ⟨true,true,false,true⟩
def fetchGoat : Bank := ⟨false,true,false,true⟩

def levels : List (Bank × ℕ) := [(origin,0),(goatAcross,1),(returnAlone,2),
  (wolfAcross,3),(cabbageAcross,3),(wolfOnly,4),(cabbageOnly,4),(bothAcross,5),
  (fetchGoat,6),(goal,7)]

theorem checked : Certificate moves origin levels := by
  unfold Certificate
  decide +kernel

theorem steps : distance moves origin goal = 7 := exact_distance _ checked (n := 7) (by decide)

def first : List Bank := [goatAcross,returnAlone,wolfAcross,wolfOnly,bothAcross,fetchGoat,goal]
def second : List Bank := [goatAcross,returnAlone,cabbageAcross,cabbageOnly,bothAcross,fetchGoat,goal]

def plans (s : Bank) : ℕ → List (List Bank)
  | 0 => if s = goal then [[]] else []
  | n+1 => (moves s).flatMap fun v => (plans v n).map (v :: ·)

theorem member {s : Bank} {l : List Bank} {n : ℕ} :
    l ∈ plans s n ↔ l.length = n ∧ follows moves s l goal := by
  induction n generalizing s l with
  | zero =>
    cases l <;> by_cases h : s = goal <;> simp [plans,h,follows]
  | succ n ih =>
    cases l <;> simp [plans,follows,ih,and_comm,and_left_comm,and_assoc]

theorem two_plans : ∀ l, l.length = 7 ∧ follows moves origin l goal ↔ l = first ∨ l = second := by
  intro l
  rw [← member,show plans origin 7 = [first,second] by decide +kernel]
  simp

theorem shortest (l : List Bank) (h : l = first ∨ l = second) :
    ∃ p : Chain (transition moves) origin goal, p.vertices = origin :: l ∧ p.Shortest :=
  optimal _ checked l ((two_plans l).mpr h).2 (by rw [((two_plans l).mpr h).1];decide)

end Xu.RiverCrossing
