import XuGraph.Chapter06.KocholRotate

namespace Xu
open Finset ModThree DGraph.Six
open scoped Classical
section
namespace Kochol

variable {V E W F : Type} {G : UGraph V E} {D H : DGraph V E}
  {k : ℕ} {x y z : V} {A B S : Finset V}
namespace Display

abbrev Pattern := Fin 5 → T × T

def options : List (T × T) := [(1,1),(1,-1),(-1,1),(-1,-1)]

def patterns : List Pattern := do
  let a ← options
  let b ← options
  let c ← options
  let d ← options
  let e ← options
  return ![a,b,c,d,e]

def step (r : Pattern) (i : Fin 5) := (r i).1 + (r i).2
def spoke (r : Pattern) (i : Fin 5) := step r (i-1) - step r i

def rows := patterns.filter fun r => decide (∀ i, spoke r i ≠ 0)

def sums := (rows.map fun r => (List.finRange 5).map (step r)).eraseDups

def suited (r : Pattern) (i : Fin 5) : Bool := decide (step r (i-1) ≠ 0 ∧ step r i ≠ 0)

theorem complete (r : Pattern) :
    r ∈ rows ↔ ∀ i, (r i).1 ≠ 0 ∧ (r i).2 ≠ 0 ∧ spoke r i ≠ 0 := by
  have opt (v : T × T) : v ∈ options ↔ v.1 ≠ 0 ∧ v.2 ≠ 0 := by
    revert v
    decide
  have pat : r ∈ patterns ↔ ∀ i, r i ∈ options := by
    simp only [patterns,List.bind_eq_flatMap,List.mem_flatMap,List.pure_def,List.mem_singleton]
    constructor
    · rintro ⟨a,p,b,q,c,u,d,w,e,v,rfl⟩ i
      fin_cases i
      · exact p
      · exact q
      · exact u
      · exact w
      exact v
    intro h
    refine ⟨_,h 0,_,h 1,_,h 2,_,h 3,_,h 4,?_⟩
    funext i
    fin_cases i <;> rfl
  rw [rows,List.mem_filter,pat,decide_eq_true_eq]
  simp only [opt]
  grind

theorem balanced (r : Pattern) (i : Fin 5) :
    spoke r i + step r i - step r (i-1) = 0 := by simp [spoke]

theorem center (r : Pattern) : ∑ i, spoke r i = 0 := by
  rw [show (∑ i, spoke r i) = (∑ i, step r (i-1)) - ∑ i, step r i from sum_sub_distrib (fun i => step r (i-1)) (step r),
    show (∑ i, step r (i-1)) = ∑ i, step r i from Equiv.sum_comp (Equiv.subRight (1:Fin 5)) (step r),
    sub_self]

theorem found {r : Pattern} (e : r ∈ rows) : ∃ i, suited r i = true := by
  have n := (complete r).mp e
  obtain ⟨i,p,q⟩ := adjacent (step r) (fun i t => (n i).2.2 (by simp [spoke,t]))
  exact ⟨i,by simp [suited,p,q]⟩

theorem selected {r : Pattern} {i : Fin 5} (e : r ∈ rows) (h : suited r i = true) :
    (r i).1 = -(spoke r i) ∧ (r i).2 = -(spoke r i) ∧
    (r (i-1)).1 = spoke r i ∧ (r (i-1)).2 = spoke r i := by
  have n := (complete r).mp e
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact signs _ _ _ _ _ (n i).2.2 (n i).1 (n i).2.1 (n _).1 (n _).2.1 (balanced r i) b a

set_option maxHeartbeats 1600000 in
theorem counts : rows.length = 100 ∧ sums.length = 30 := by decide +kernel

end Display

end Kochol

end
end Xu
