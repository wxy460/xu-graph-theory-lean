import XuGraph.Chapter01.MatrixWalks

namespace Xu.DGraph
variable {V E : Type*} (D : DGraph V E) {x y z : V} {i j k : ℕ}

def WalkAt (x y : V) (k : ℕ) := ∃ p : D.DirectedWalk x y, p.length = k

def AllAt (k : ℕ) := ∀ x y, D.WalkAt x y k

def Primitive := ∃ k, 0 < k ∧ D.AllAt k

noncomputable def exponent := sInf {k | 0 < k ∧ D.AllAt k}

theorem walk_zero (x : V) : D.WalkAt x x 0 := ⟨.nil _,rfl⟩

theorem walk_zero_iff : D.WalkAt x y 0 ↔ x = y :=
  ⟨fun ⟨p,e⟩ => p.zero_endpoints e,fun h => h ▸ D.walk_zero x⟩

theorem walk_one : D.WalkAt x y 1 ↔ D.Arc x y := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | nil => contradiction
    | cons e step p =>
      have eq := p.zero_endpoints (Nat.succ.inj h)
      exact ⟨e,eq ▸ step⟩
  rintro ⟨e,step⟩
  exact ⟨.cons e step (.nil _),rfl⟩

theorem walk_succ : D.WalkAt x y (k+1) ↔ ∃ z, D.Arc x z ∧ D.WalkAt z y k := by
  constructor
  · rintro ⟨p,h⟩
    cases p with
    | nil => contradiction
    | cons e s q => exact ⟨_,⟨e,s⟩,q,Nat.succ.inj h⟩
  rintro ⟨z,⟨e,s⟩,q,rfl⟩
  exact ⟨.cons e s q,rfl⟩

theorem WalkAt.join {D : DGraph V E} (a : D.WalkAt x y i) (b : D.WalkAt y z j) :
    D.WalkAt x z (i+j) := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact ⟨p.append q,p.append_length _⟩

theorem WalkAt.iterate {D : DGraph V E} (h : D.WalkAt x x k) (m : ℕ) :
    D.WalkAt x x (m*k) := by
  induction m with
  | zero => rw [zero_mul];exact D.walk_zero _
  | succ m ih => rw [Nat.succ_mul];exact ih.join h

theorem walk_add : D.WalkAt x y (i+j) ↔ ∃ z, D.WalkAt x z i ∧ D.WalkAt z y j := by
  refine ⟨?_,fun ⟨_,p,q⟩ => p.join q⟩
  induction i generalizing x with
  | zero => rw [zero_add];exact fun h => ⟨_,D.walk_zero x,h⟩
  | succ i ih =>
    rw [Nat.succ_add,walk_succ]
    rintro ⟨z,a,h⟩
    obtain ⟨u,p,q⟩ := ih h
    exact ⟨u,D.walk_succ.mpr ⟨z,a,p⟩,q⟩

theorem walk_short [Fintype V] (s : D.Strong) (x y) :
    ∃ k, k < D.order ∧ D.WalkAt x y k := by
  obtain ⟨p⟩ := Chain.of_reach (R := D.step) (s x y)
  obtain ⟨q,nd,_⟩ := p.erase_repetitions
  have le := List.Nodup.length_le_card nd
  rw [Chain.length_vertices] at le
  exact ⟨q.length,le,q,rfl⟩

theorem all_later (pos : 0 < k) (h : D.AllAt k) (le : k ≤ j) : D.AllAt j := by
  induction j,le using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    intro x y
    obtain ⟨p,len⟩ := h x x
    cases p with
    | nil => rw [← len] at pos;contradiction
    | cons e a q => exact D.walk_succ.mpr ⟨_,⟨e,a⟩,ih _ y⟩

theorem primitive_strong (h : D.Primitive) : D.Strong := by
  obtain ⟨_,_,all⟩ := h
  intro a b
  obtain ⟨p,_⟩ := all a b
  exact p.reach

theorem exponent_spec (h : D.Primitive) : 0 < D.exponent ∧ D.AllAt D.exponent :=
  Nat.sInf_mem (show {k | 0 < k ∧ D.AllAt k}.Nonempty from h)

theorem exponent_le (pos : 0 < k) (h : D.AllAt k) : D.exponent ≤ k :=
  Nat.sInf_le (show k ∈ {k | 0 < k ∧ D.AllAt k} from ⟨pos,h⟩)

theorem all_iff (h : D.Primitive) (pos : 0 < k) : D.AllAt k ↔ D.exponent ≤ k :=
  ⟨D.exponent_le pos,D.all_later (D.exponent_spec h).1 (D.exponent_spec h).2⟩

theorem exponent_eq (pos : 0 < k) (h : D.AllAt k)
    (prev : 1 < k → ¬D.AllAt (k-1)) : D.exponent = k := by
  refine le_antisymm (D.exponent_le pos h) (le_of_not_gt ?_)
  intro lt
  obtain ⟨p,e⟩ := D.exponent_spec ⟨k,pos,h⟩
  exact prev (by omega) (D.all_later p e (by omega))

theorem all_power [Fintype V] [Fintype E] [DecidableEq V] :
    D.AllAt k ↔ ∀ x y, 0 < (D.adjMatrix^k) x y :=
  forall_congr' fun x => forall_congr' fun y => (D.pow_pos_iff k x y).symm

end Xu.DGraph
