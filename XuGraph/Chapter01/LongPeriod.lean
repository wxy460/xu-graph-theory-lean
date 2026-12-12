import XuGraph.Chapter01.PrimitiveTournaments

namespace Xu.DGraph

variable {V E : Type*} (D : DGraph V E) {n : ℕ}

theorem sequence_of_walk {x y : V} (w : D.WalkAt x y n) :
    ∃ f : ℕ → V, f 0 = x ∧ f n = y ∧ ∀ i < n, D.Arc (f i) (f (i+1)) := by
  induction n generalizing x with
  | zero =>
    have e := D.walk_zero_iff.mp w
    exact ⟨fun _ => x,rfl,e,fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨z,a,r⟩ := D.walk_succ.mp w
    obtain ⟨f,b,c,p⟩ := ih r
    refine ⟨fun i => Nat.casesOn i x f,rfl,c,?_⟩
    rintro (_|i) h
    · exact (show D.Arc x (f 0) by rwa [b])
    exact p i (by omega)

structure CyclicOrder (n : ℕ) (f : ℕ → V) : Prop where
  step : ∀ i, D.Arc (f i) (f (i+1))
  period : ∀ i, f (i+n) = f i

theorem cyclic_sequence (pos : 0 < n) (c : Chain.CycleLength D.step n) :
    ∃ f, D.CyclicOrder n f := by
  obtain ⟨x,p,_,e⟩ := c
  obtain ⟨f,b,l,h⟩ := D.sequence_of_walk (show D.WalkAt x x n from ⟨p,e⟩)
  refine ⟨fun i => f (i%n),?_,fun i => by rw [Nat.add_mod_right]⟩
  intro i
  have lt := Nat.mod_lt i pos
  have a := h _ lt
  rw [← Nat.mod_add_mod]
  rcases (Nat.succ_le_of_lt lt).eq_or_lt with eq | less
  · change i%n+1=n at eq
    rw [eq,l,← b] at a
    rwa [eq,Nat.mod_self]
  rwa [Nat.mod_eq_of_lt less]

variable {D} {f : ℕ → V}

theorem CyclicOrder.walk (h : D.CyclicOrder n f) (i j : ℕ) (le : i ≤ j) :
    D.WalkAt (f i) (f j) (j-i) := by
  induction j,le using Nat.le_induction with
  | base => rw [Nat.sub_self];exact D.walk_zero _
  | succ j le ih =>
    rw [show j+1-i = j-i+1 by omega]
    exact ih.join (D.walk_one.mpr (h.step j))

theorem CyclicOrder.shift (h : D.CyclicOrder n f) (d : ℕ) :
    D.CyclicOrder n (fun i => f (d+i)) :=
  ⟨fun i => h.step (d+i),fun i => by rw [← add_assoc,h.period]⟩

variable (D) [Fintype V]

def LongCycles (n : ℕ) := ∀ k, Chain.CycleLength D.step k → n-1 ≤ k

theorem long_return (h : D.LongCycles n) {k : ℕ} {x : V} (p : 0 < k)
    (w : D.WalkAt x x k) : n-1 ≤ k := by
  have c := D.closed_in_sums w
  change k ∈ AddSubmonoid.closure (D.cycleLengths : Set ℕ) at c
  clear w
  induction c using AddSubmonoid.closure_induction with
  | mem i hi => exact h _ (D.cycle_mem.mp hi)
  | zero => contradiction
  | add i j _ _ a b =>
    by_cases hi : 0 < i
    · exact (a hi).trans (Nat.le_add_right _ _)
    exact (b (by omega)).trans (Nat.le_add_left _ _)

theorem full_length (p : D.Primitive) (ord : D.order = n) (big : 3 ≤ n)
    (h : D.LongCycles n) : Chain.CycleLength D.step n := by
  by_contra bad
  have dv : n-1 ∣ D.period := by
    apply Nat.dvd_setGcd_iff.mpr
    intro k hk
    have c := D.cycle_mem.mp hk
    have le := h k c
    have ge : k ≤ D.order := c.bound.2
    have ne : k ≠ n := fun e => bad (e ▸ c)
    rw [show k = n-1 by omega]
  rw [D.primitive_period p,Nat.dvd_one] at dv
  omega

variable {D}

theorem CyclicOrder.equiv (h : D.CyclicOrder n f) (ord : D.order = n)
    (big : 3 ≤ n) (g : D.LongCycles n) :
    ∃ e : Fin n ≃ V, ∀ i, e i = f i.val := by
  have diff (i j : ℕ) (lt : i < j) (hi : j < n) (eq : f i = f j) : False := by
    have a := h.walk i j lt.le
    have b := h.walk j (i+n) (by omega)
    rw [h.period,eq] at b
    rw [eq] at a
    have := D.long_return g (by omega) a
    have := D.long_return g (by omega) b
    omega
  let p (i : Fin n) := f i.val
  have inj : Function.Injective p := by
    intro i j e
    rcases lt_trichotomy i.val j.val with lt|eq|lt
    · exact (diff _ _ lt j.isLt e).elim
    · exact Fin.ext eq
    exact (diff _ _ lt i.isLt e.symm).elim
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr
    ⟨inj,(Fintype.card_fin _).trans ord.symm⟩),fun _ => rfl⟩

theorem CyclicOrder.successor (h : D.CyclicOrder n f) (g : D.LongCycles n) (i j : ℕ)
    (lo : i < j) (hi : j ≤ i+n) (a : D.Arc (f i) (f j)) :
    j = i+1 ∨ j = i+2 := by
  have p := h.walk j (i+n) hi
  rw [h.period] at p
  have b := (D.walk_one.mpr a).join p
  have := D.long_return g (by omega) b
  omega

theorem CyclicOrder.separated (h : D.CyclicOrder n f) (g : D.LongCycles n) (i j : ℕ)
    (lo : i+2 ≤ j) (hi : j+2 ≤ i+n)
    (a : D.Arc (f i) (f (i+2))) (b : D.Arc (f j) (f (j+2))) : False := by
  have p := h.walk (j+2) (i+n) hi
  rw [h.period] at p
  have w := (((D.walk_one.mpr a).join (h.walk _ _ lo)).join (D.walk_one.mpr b)).join p
  have := D.long_return g (by omega) w
  omega

end Xu.DGraph
