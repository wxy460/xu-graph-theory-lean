import XuGraph.Chapter05.Ports

namespace Xu.UGraph
open Finset
variable {V E : Type*} {G : UGraph V E}

def Sides.restrict (B : G.Sides) (F : Finset E) : (G.onEdges F).Sides where
  X := B.X
  Y := B.Y
  xne := B.xne
  yne := B.yne
  apart := B.apart
  total := B.total
  cross := fun e => B.cross e.val

theorem extend_resolution {k : ℕ} {M : Set E} (h : G.PerfectMatching M)
    {T : Finset E} (eq : ∀ e, e ∈ T ↔ e ∉ M) {g : T → Fin k} (r : (G.onEdges T).Resolution g) :
    ∃ f : E → Fin (k+1), G.Resolution f := by
  classical
  let f (e : E) : Fin (k+1) := if a : e ∈ T then (g ⟨e,a⟩).succ else 0
  have a : {e | f e = 0} = M := by
    ext e
    simp only [Set.mem_setOf_eq,f]
    split
    next t => simp [(eq _).mp t]
    next t => simp [not_not.mp (mt (eq _).mpr t)]
  refine ⟨f,fun i => ?_⟩
  cases i using Fin.cases with
  | zero => rw [a];exact h
  | succ j =>
    apply (perfect_at h.1.1).mpr
    intro x
    obtain ⟨e,⟨m,b⟩,u⟩ := (perfect_at (r j).1.1).mp (r j) x
    change g e = j at m
    refine ⟨e.val,⟨?_,b⟩,?_⟩
    · simp [f,e.property,m]
    rintro d ⟨v,w⟩
    change f d = j.succ at v
    unfold f at v
    split at v
    next q => exact congrArg Subtype.val (u ⟨d,q⟩ ⟨Fin.succ_inj.mp v,w⟩)
    next => exact (Fin.succ_ne_zero _ v.symm).elim

variable [Fintype V] [Fintype E] [DecidableEq V]

omit [Fintype V] in
theorem Factor.complement [DecidableEq E] {k l : ℕ} {S : Finset E} (a : G.Factor k S)
    (r : G.Regular (k+l)) : G.Factor l Sᶜ := by
  intro v
  have t : G.degreeOn S v + G.degreeOn Sᶜ v = G.degree v := sum_add_sum_compl S _
  rw [a v,r v] at t
  exact Nat.add_left_cancel t

theorem Sides.regular_resolution (B : G.Sides) {k : ℕ} (p : 0 < k) (r : G.Regular k) :
    ∃ f : E → Fin k, G.Resolution f := by
  classical
  induction k generalizing E with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have a : G.Factor 1 univ := r
      refine ⟨fun _ => 0,fun i => ?_⟩
      rw [show i = 0 by omega]
      simpa using (one_factor B.no_loops).mp a
    | succ l =>
      obtain ⟨M,h⟩ := B.regular_perfect p r
      have a : G.Factor 1 M.toFinset := (one_factor B.no_loops).mpr (by simpa using h)
      have b := a.complement (l := l+1) (by rwa [add_comm])
      obtain ⟨g,w⟩ := ih (B.restrict _) (by omega) (factor_iff.mp b)
      exact extend_resolution h (fun _ => by simp) w

theorem Sides.one_factorable (B : G.Sides) {k : ℕ} (p : 0 < k) (r : G.Regular k) :
    G.Factorable 1 := by
  obtain ⟨_,f⟩ := B.regular_resolution p r
  haveI : NeZero k := ⟨p.ne'⟩
  exact f.factorable

end Xu.UGraph
