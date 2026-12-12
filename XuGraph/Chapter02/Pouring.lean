import XuGraph.Chapter02.StateSearch

namespace Xu.Pouring
open StateSearch
abbrev State := ℕ × ℕ × ℕ

def initial (A : ℕ) : State := (A,0,0)

def Valid (A B C : ℕ) (s : State) :=
  s.1 ≤ A ∧ s.2.1 ≤ B ∧ s.2.2 ≤ C ∧ s.1+s.2.1+s.2.2 = A

def Boundary (B C : ℕ) (s : State) :=
  s.1 = 0 ∨ s.2.1 = 0 ∨ s.2.2 = 0 ∨ s.2.1 = B ∨ s.2.2 = C

def Halves (s : State) :=
  (s.1 = s.2.1 ∧ s.2.2 = 0) ∨ (s.1 = s.2.2 ∧ s.2.1 = 0) ∨ (s.2.1 = s.2.2 ∧ s.1 = 0)

def pour (A B C : ℕ) (s : State) : List State :=
  let (a,b,c) := s
  let ab := min a (B-b)
  let ac := min a (C-c)
  let ba := min b (A-a)
  let bc := min b (C-c)
  let ca := min c (A-a)
  let cb := min c (B-b)
  [(a-ab,b+ab,c),(a-ac,b,c+ac),(a+ba,b-ba,c),(a,b-bc,c+bc),(a+ca,b,c-ca),(a,b+cb,c-cb)].filter
    (· != s)

theorem legal {A B C : ℕ} {s t : State} (valid : Valid A B C s) (step : t ∈ pour A B C s) :
    t ≠ s ∧ Valid A B C t ∧ Boundary B C t := by
  rcases s with ⟨a,b,c⟩
  obtain ⟨m,h⟩ := List.mem_filter.mp step
  refine ⟨bne_iff_ne.mp h,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [Valid,Boundary] at * <;> omega

def Possible (A B C : ℕ) (s : State) :=
  Relation.ReflTransGen (fun x y => y ∈ pour A B C x) (initial A) s

theorem invariant {A B C : ℕ} {s : State} (h : Possible A B C s) :
    Valid A B C s ∧ Boundary B C s := by
  induction h with
  | refl => simp [Valid,Boundary,initial]
  | tail _ a ih => exact (legal ih.1 a).2

def states (A B C : ℕ) : List State :=
  (List.range (B+1)).flatMap fun b =>
    ((List.range (C+1)).filter fun c => decide (b+c ≤ A)).map fun c => (A-b-c,b,c)

theorem states_iff {A B C : ℕ} (s : State) : s ∈ states A B C ↔ Valid A B C s := by
  rcases s with ⟨a,b,c⟩
  simp only [states,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq,Valid]
  constructor
  · rintro ⟨u,h,v,⟨j,k⟩,_,rfl,rfl⟩
    omega
  exact fun h => ⟨b,by omega,c,⟨by omega,by omega⟩,by omega,rfl,rfl⟩

def boundaryStates (A B C : ℕ) :=
  (states A B C).filter fun s => decide (s.1 = 0 ∨ s.2.1 = 0 ∨ s.2.2 = 0 ∨ s.2.1 = B ∨ s.2.2 = C)

def reversible (A B C : ℕ) (s : State) :=
  (pour A B C s).filter fun t => decide (s ∈ pour A B C t)

def CanSplit (A B C : ℕ) := ∃ s, Halves s ∧ Possible A B C s

end Xu.Pouring
