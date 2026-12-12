import XuGraph.Chapter01.EulerEndpoints
import XuGraph.Chapter01.CycleDistance
import XuGraph.Chapter01.Converse
import XuGraph.Chapter01.Kings

namespace Xu
open Finset
variable {V E : Type*} {x y : V} {d n k : ℕ}

namespace DGraph
variable (D : DGraph V E)

theorem forget_walk (p : D.DirectedWalk x y) :
    ∃ q : D.underlying.Walk x y, q.vertices = p.vertices ∧ q.edges = p.edges := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e h p ih =>
    obtain ⟨q,m,l⟩ := ih
    exact ⟨.cons e (D.compatible h) q,congrArg (List.cons _) m,congrArg (List.cons _) l⟩

theorem forget_euler (h : Chain.EulerFrom D.step x y) :
    Chain.EulerFrom D.underlying.step x y := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,m,l⟩ := D.forget_walk p
  exact ⟨q,by rw [Chain.Trail,l];exact hp.1,by rw [l];exact hp.2.1,by rw [m];exact hp.2.2⟩

theorem cycle_euler (n : ℕ) : (cycleGraph n).Eulerian := by
  let A := cycleGraph n
  have strong : A.Strong := A.diameter_finite.mp (by
    rw [show A.diameter = n from cycle_diameter n]
    exact ENat.coe_ne_top _)
  apply A.euler_iff.mpr
  refine ⟨A.strong_connected strong,?_⟩
  intro x
  exact (Fintype.sum_equiv (Equiv.addRight (1 : Fin (n+1))) (fun e => if e+1 = x then 1 else 0)
    (fun e => if e = x then 1 else 0) (fun _ => rfl)).symm

theorem same_end_exception : (cycleGraph 2).Connected ∧
    Chain.EulerFrom (cycleGraph 2).step 0 0 ∧
    (cycleGraph 2).outDegree 0 ≠ (cycleGraph 2).inDegree 0 + 1 := by
  obtain ⟨c,b⟩ := (cycleGraph 2).euler_iff.mp (cycle_euler 2)
  refine ⟨c,(cycle_euler 2).at_vertex 0,?_⟩
  rw [b 0]
  omega

theorem path_euler (n : ℕ) : Chain.EulerFrom (pathGraph n).step 0 (Fin.last n) := by
  apply (pathGraph n).euler_from_iff.mpr
  constructor
  · rw [connected_underlying]
    exact (UGraph.pathGraph n).diameter_finite.mp (by
      rw [UGraph.path_diameter]
      exact ENat.coe_ne_top _)
  intro v
  let f := fun z : Fin (n+1) => if z = v then 1 else 0
  have h := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  rw [add_comm (f 0)] at h
  exact h

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem regular_euler (s : D.Strong) (reg : D.Regular k) : D.Eulerian :=
  D.euler_iff.mpr ⟨D.strong_connected s,fun v => (reg v).1.trans (reg v).2.symm⟩

theorem complete_euler (h : D.Complete) : D.Eulerian := by
  classical
  have strong : D.Strong := by
    intro u v
    by_cases eq : u = v
    · subst v;exact .refl
    exact .single (h.2 u v eq)
  refine D.euler_iff.mpr ⟨D.strong_connected strong,?_⟩
  intro v
  change D.outDegree v = D.reverse.outDegree v
  rw [D.out_card h.1,D.reverse.out_card (D.reverse_simple h.1)]
  congr 1
  ext u
  simp only [mem_filter,mem_univ,true_and]
  by_cases eq : v = u
  · subst u
    have no : ¬D.Arc v v := by
      rintro ⟨e,m⟩
      exact h.1.1 e ((congrArg Prod.fst m).trans (congrArg Prod.snd m).symm)
    exact iff_of_false no (fun ⟨e,m⟩ => no ⟨e,D.reverse_step.mp m⟩)
  obtain ⟨e,m⟩ := h.2 u v (Ne.symm eq)
  exact iff_of_true (h.2 v u eq) ⟨e,D.reverse_step.mpr m⟩

end DGraph

theorem UGraph.cycle_euler (n : ℕ) : (UGraph.cycleGraph n).Eulerian := by
  obtain ⟨u,m⟩ := DGraph.cycle_euler n
  exact ⟨u,(DGraph.cycleGraph n).forget_euler m⟩

theorem UGraph.path_euler (n : ℕ) : Chain.EulerFrom (UGraph.pathGraph n).step 0 (Fin.last n) :=
  (DGraph.pathGraph n).forget_euler (DGraph.path_euler n)

theorem deBruijn_euler (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (deBruijn d n hd hn).graph.Eulerian := by
  obtain ⟨s,r,_⟩ := deBruijn_parameters hd hn
  exact DGraph.regular_euler _ s r

theorem kautz_euler (hd : 2 ≤ d) (hn : 1 ≤ n) :
    (kautz d n hd hn).graph.Eulerian := by
  obtain ⟨s,r,_⟩ := kautz_parameters hd hn
  exact DGraph.regular_euler _ s r

end Xu
