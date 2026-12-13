import XuGraph.Chapter06.RevisedFlow
import XuGraph.Chapter02.RootedDistances

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {D H : DGraph V E} {k m : ℕ}
  {x y z : V} {e a : E} {f g : E → ℤ}

namespace DGraph

variable [DecidableEq V] [DecidableEq E]

def arrowSum (D : DGraph V E) : {u v : V} → D.underlying.Walk u v → E → ℤ
  | _,_,.nil _ => 0
  | u,_,.cons a _ p => Pi.single a (if D.tail a = u then 1 else -1) + D.arrowSum p

theorem arrow_real (p : D.underlying.Walk x y) (i : E) :
    (D.arrowSum p i : ℝ) = D.signedWalk p i := by
  induction p with
  | nil => simp [arrowSum,signedWalk]
  | cons a _ p ih =>
    simp only [arrowSum,signedWalk,Pi.add_apply,Int.cast_add,ih]
    rcases eq_or_ne i a with rfl|t
    · simp
    simp [t]

theorem arrow_values (p : D.underlying.Walk x y) (t : p.Trail) (i : E) :
    (i ∈ p.edges → D.arrowSum p i = 1 ∨ D.arrowSum p i = -1) ∧
      (i ∉ p.edges → D.arrowSum p i = 0) := by
  constructor
  · intro m
    have h := D.signed_on p t m
    rw [← arrow_real] at h
    exact_mod_cast h
  intro m
  have h := D.signed_outside p m
  rw [← arrow_real] at h
  exact_mod_cast h

variable [Fintype E] [Fintype V]

theorem arrow_flow (p : D.underlying.Walk x x) (t : p.IsCycle) :
    D.KFlow 2 (D.arrowSum p) ∧ D.arrowSum p ≠ 0 := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp only [IntegerFlow,arrow_real]
    exact D.mem_cycleSpace.mp (D.closed_vector p)
  · intro i
    obtain ⟨a,b⟩ := arrow_values p t.2.2 i
    rw [abs_lt]
    by_cases j : i ∈ p.edges
    · have := a j;omega
    have := b j;omega
  intro z
  have n : 0 < p.edges.length := t.1
  obtain ⟨i,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos n)
  have h := (arrow_values p t.2.2 i).1 m
  simp [z] at h

omit [DecidableEq V] [DecidableEq E] in
theorem cycle_kflow (h : ∃ n, Chain.CycleLength D.underlying.step n) (m : 2 ≤ k) :
    ∃ f, D.KFlow k f ∧ f ≠ 0 := by
  classical
  obtain ⟨_,_,p,c,_⟩ := h
  exact ⟨_,(arrow_flow p c).1.mono m,(arrow_flow p c).2⟩

omit [DecidableEq E] in
theorem even_supported {S : Finset E} (u : D.underlying.EvenOn S) :
    ∃ f, D.KFlow 2 f ∧ ∀ i, f i ≠ 0 ↔ i ∈ S := by
  classical
  have even : (D.onEdges S).underlying.EvenGraph := by
    intro v
    have eq : D.underlying.degreeOn S v = (D.onEdges S).underlying.degree v :=
      sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl)
        (fun a => UGraph.multiplicity v (D.underlying.ends a))
    exact eq ▸ u v
  obtain ⟨g,⟨q,h⟩,t⟩ := two_iff.mpr even
  let f : E → ℤ := fun e => if i : e ∈ S then g ⟨e,i⟩ else 0
  refine ⟨f,⟨integer_iff.mpr ?_,?_⟩,?_⟩
  · intro v
    rw [netFlux,← sum_subset (subset_univ S) (fun i _ n => by simp [f,n]),
      sum_subtype S (p := fun a => a ∈ S) (fun _ => Iff.rfl)]
    refine Eq.trans (sum_congr rfl ?_) (integer_iff.mp q v)
    intro i _
    simp only [f,dif_pos i.property]
    rfl
  · intro i
    by_cases b : i ∈ S
    · simpa [f,b] using h ⟨i,b⟩
    simp [f,b]
  intro i
  by_cases b : i ∈ S
  · simp [f,b,t ⟨i,b⟩]
  simp [f,b]

omit [DecidableEq E] in
theorem even_signed {S : Finset E} (u : D.underlying.EvenOn S) :
    ∃ f ∈ D.cycleSpace, SignedSupport S f := by
  obtain ⟨f,h,t⟩ := even_supported u
  refine ⟨_,D.mem_cycleSpace.mpr h.1,?_,?_⟩
  · intro i b
    have g := (t i).mpr b
    have l := abs_lt.mp (h.2 i)
    rcases (show f i = 1 ∨ f i = -1 from by omega) with a|a <;> simp [a]
  intro i b
  simp [not_not.mp (mt (t i).mp b)]

end DGraph

end
end Xu
