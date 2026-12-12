import XuGraph.Chapter01.Euler

namespace Xu
open Finset
variable {V E : Type*} {R : E → V → V → Prop} {x y : V}

namespace Chain

def edgeSum (p : Chain R x y) (f : E → ℕ) := (p.edges.map f).sum

variable [Fintype E] {p : Chain R x y}

theorem Trail.sum_le (h : p.Trail) (f : E → ℕ) : p.edgeSum f ≤ ∑ e, f e := by
  classical
  rw [edgeSum,← List.sum_toFinset f h]
  exact sum_le_sum_of_subset (subset_univ _)

theorem Trail.sum_eq (h : p.Trail) (f : E → ℕ) (out : ∀ e, e ∉ p.edges → f e = 0) :
    p.edgeSum f = ∑ e, f e := by
  classical
  rw [edgeSum,← List.sum_toFinset f h]
  exact sum_subset (subset_univ _) fun e _ m => out e (fun k => m (List.mem_toFinset.mpr k))

theorem Euler.sum_eq (h : p.Euler) (f : E → ℕ) : p.edgeSum f = ∑ e, f e :=
  h.1.sum_eq f fun e no => (no (h.2.1 e)).elim

end Chain

variable [DecidableEq V]

namespace DGraph
variable (D : DGraph V E)

theorem trail_balance (p : D.DirectedWalk x y) (v : V) :
    p.edgeSum (fun e => if D.tail e = v then 1 else 0) + (if y = v then 1 else 0) =
    p.edgeSum (fun e => if D.head e = v then 1 else 0) + (if x = v then 1 else 0) := by
  induction p with
  | nil => rfl
  | @cons a b c e step p ih =>
    simp only [Chain.edgeSum,Chain.edges,List.map_cons,List.sum_cons,tail,head,step] at ih ⊢
    omega

variable [Fintype E]

def EndBalance (x y : V) :=
  ∀ v, D.outDegree v + (if y = v then 1 else 0) = D.inDegree v + (if x = v then 1 else 0)

theorem euler_balance (h : Chain.EulerFrom D.step x y) : D.EndBalance x y := by
  obtain ⟨p,hp⟩ := h
  intro v
  have e := D.trail_balance p v
  rw [hp.sum_eq,hp.sum_eq] at e
  exact e

theorem balanced_stuck (h : D.Balanced) (p : D.DirectedWalk x y)
    (tr : p.Trail) (st : p.Stuck) : x = y := by
  by_contra ne
  have sum := tr.sum_eq (fun e => if D.tail e = y then 1 else 0) (by
    intro e m
    exact if_neg (fun a => m (st (z := D.head e) (Prod.ext a rfl))))
  have le := tr.sum_le (fun e => if D.head e = y then 1 else 0)
  have eq := D.trail_balance p y
  rw [if_pos rfl,if_neg ne,sum] at eq
  have bal : D.outDegree y = D.inDegree y := h y
  rw [add_zero] at eq
  exact (Nat.not_succ_le_self (D.outDegree y)) (eq.trans_le (le.trans_eq bal.symm))

theorem euler_iff [Fintype V] : D.Eulerian ↔ D.Connected ∧ D.Balanced := by
  constructor
  · intro h
    refine ⟨D.connected_of_euler h.hasTrail,?_⟩
    obtain ⟨x,m⟩ := h
    exact fun v => Nat.add_right_cancel (D.euler_balance m v)
  rintro ⟨con,bal⟩
  exact Chain.euler_of_stuck D.compatible D.vertices (fun e => ⟨D.tail e,D.head e,rfl⟩)
    ((D.balanced_strong bal).mpr con) (fun _ _ => D.balanced_stuck bal)

end DGraph

namespace UGraph
variable (G : UGraph V E)

theorem walk_parity (p : G.Walk x y) (v : V) :
    Even (p.edgeSum (fun e => multiplicity v (G.ends e))) ↔ (x = v ↔ y = v) := by
  induction p with
  | nil => simp [Chain.edgeSum,Chain.edges]
  | @cons a b c e step p ih =>
    change Even (multiplicity v (G.ends e) + p.edgeSum (fun f => multiplicity v (G.ends f))) ↔ _
    rw [Nat.even_add,ih,step]
    change ((Even ((if a = v then 1 else 0) + (if b = v then 1 else 0) : ℕ) ↔
      (b = v ↔ c = v)) ↔ (a = v ↔ c = v))
    by_cases av : a = v <;> by_cases bv : b = v <;> simp [av,bv]

variable [Fintype E]

def EndParity (x y : V) := ∀ v, Even (G.degree v) ↔ (x = v ↔ y = v)

theorem euler_parity (h : Chain.EulerFrom G.step x y) : G.EndParity x y := by
  obtain ⟨p,hp⟩ := h
  intro v
  have e := G.walk_parity p v
  rw [hp.sum_eq] at e
  exact e

theorem even_stuck (h : G.EvenGraph) (p : G.Walk x y) (tr : p.Trail) (st : p.Stuck) : x = y := by
  have sum := tr.sum_eq (fun e => multiplicity y (G.ends e)) (by
    intro e m
    obtain ⟨⟨a,b⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
    have ay : a ≠ y := fun k => m (st (z := b) (k ▸ eq.symm))
    have by' : b ≠ y := fun k => m (st (z := a) (k ▸ eq.symm.trans Sym2.eq_swap))
    simp [← eq,multiplicity,ay,by'])
  exact ((G.walk_parity p y).mp (sum.symm ▸ h y)).mpr rfl

theorem euler_iff : G.Eulerian ↔ G.Connected ∧ G.EvenGraph := by
  constructor
  · intro h
    refine ⟨G.connected_of_euler h.hasTrail,?_⟩
    obtain ⟨x,m⟩ := h
    exact fun v => (G.euler_parity m v).mpr Iff.rfl
  rintro ⟨con,even⟩
  refine Chain.euler_of_stuck (ends := G.ends) (fun _ _ _ h => h) G.vertices ?_ con
    (fun _ _ => G.even_stuck even)
  intro e
  obtain ⟨⟨a,b⟩,eq⟩ := Sym2.mk_surjective (G.ends e)
  exact ⟨a,b,eq.symm⟩

end UGraph
end Xu
