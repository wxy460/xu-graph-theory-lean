import XuGraph.Chapter02.CutCycleSpaces
import XuGraph.Chapter02.FundamentalBonds
import XuGraph.Chapter01.Bridges

namespace Xu
open Finset Matrix
variable {V E : Type*}

def SignedSupport (B : Finset E) (g : E → ℝ) :=
  (∀ e ∈ B, g e = 1 ∨ g e = -1) ∧ ∀ e ∉ B, g e = 0

theorem SignedSupport.nonzero {B : Finset E} {g : E → ℝ} (h : SignedSupport B g) {e : E} :
    g e ≠ 0 ↔ e ∈ B := by
  refine ⟨fun n => by by_contra k; exact n (h.2 e k),fun m => ?_⟩
  rcases h.1 _ m with a|a <;> simp [a]

namespace DGraph
variable (D : DGraph V E) {e : E} {x y : V}

theorem cut_sign_cases (S : Set V) :
    (e ∈ D.underlying.cut S → D.cutSign S e = 1 ∨ D.cutSign S e = -1) ∧
    (e ∉ D.underlying.cut S → D.cutSign S e = 0) := by
  classical
  rw [D.underlying.sides (show D.underlying.ends e = s(D.tail e,D.head e) from rfl)]
  by_cases a : D.tail e ∈ S <;> by_cases b : D.head e ∈ S <;>
    simp [cutSign,Leaves,Enters,a,b]

theorem signed_cut {B : Finset E} (b : D.underlying.CutEdges B) :
    ∃ g, D.CutVector g ∧ SignedSupport B g := by
  obtain ⟨S,h⟩ := b
  exact ⟨D.cutSign S,D.cutSign_vector S,fun _ m => (D.cut_sign_cases S).1 ((h _).mp m),
    fun _ n => (D.cut_sign_cases S).2 (mt (h _).mpr n)⟩

variable [DecidableEq V] [DecidableEq E]

noncomputable def signedWalk : {x y : V} → D.underlying.Walk x y → E → ℝ
  | _,_,.nil _ => 0
  | u,_,.cons a _ p => Pi.single a (if D.tail a = u then 1 else -1) + signedWalk p

omit [DecidableEq E] in
theorem signed_step (a : D.underlying.step e x y) (p : V → ℝ) :
    D.potentialDiff p e * (if D.tail e = x then 1 else -1) = p x - p y := by
  have eq : s(D.tail e,D.head e) = s(x,y) := a
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [potentialDiff]
  unfold potentialDiff
  split
  next h => rw [h];simp
  ring

theorem signed_outside (p : D.underlying.Walk x y) (n : e ∉ p.edges) : D.signedWalk p e = 0 := by
  induction p with
  | nil => rfl
  | cons a _ p ih =>
    have h := not_or.mp (mt List.mem_cons.mpr n)
    rw [signedWalk,Pi.add_apply,Pi.single_eq_of_ne h.1,ih h.2,add_zero]

theorem signed_on (p : D.underlying.Walk x y) (t : p.Trail) (m : e ∈ p.edges) :
    D.signedWalk p e = 1 ∨ D.signedWalk p e = -1 := by
  induction p with
  | nil => exact (List.not_mem_nil m).elim
  | cons a _ p ih =>
    have h := List.nodup_cons.mp t
    rw [signedWalk,Pi.add_apply]
    rcases List.mem_cons.mp m with eq|b
    · subst a
      rw [Pi.single_eq_same,D.signed_outside p h.1,add_zero]
      split <;> simp
    rw [Pi.single_eq_of_ne (show e ≠ a from fun q => h.1 (q ▸ b)),zero_add]
    exact ih h.2 b

variable [Fintype E]

theorem path_evaluation (p : D.underlying.Walk x y) (u : V → ℝ) :
    D.potentialDiff u ⬝ᵥ D.signedWalk p = u x - u y := by
  induction p with
  | nil => simp [signedWalk]
  | cons a h p ih =>
    rw [signedWalk,dotProduct_add,dotProduct_single,D.signed_step h,ih]
    ring

variable [Fintype V]

theorem closed_vector (p : D.underlying.Walk x x) : D.signedWalk p ∈ D.cycleSpace := by
  apply D.cycle_orthogonal.mpr
  intro g b
  obtain ⟨u,rfl⟩ := D.mem_cutSpace.mp b
  rw [D.path_evaluation,sub_self]

theorem signed_cycle {C : Finset E} (c : Chain.CycleEdges D.underlying.step C) :
    ∃ f ∈ D.cycleSpace, SignedSupport C f := by
  obtain ⟨x,p,t,m⟩ := c
  exact ⟨D.signedWalk p,D.closed_vector p,fun _ h => D.signed_on p t.2.2 ((m _).mp h),
    fun _ n => D.signed_outside p (mt (m _).mpr n)⟩

omit [DecidableEq E] in
theorem bridge_vanish {f : E → ℝ} (h : D.CycleVector f) (b : D.underlying.Bridge e) : f e = 0 := by
  classical
  have eq := D.orthogonal ((D.single_in_range e).mpr (D.underlying.bridge_cut b))
    (D.mem_cycleSpace.mpr h)
  simpa [dotProduct_comm (Pi.single e (1 : ℝ)),dotProduct_single] using eq

end DGraph
end Xu
