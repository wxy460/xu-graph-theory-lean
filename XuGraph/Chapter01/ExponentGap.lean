import XuGraph.Chapter01.LongPeriod

namespace Xu.DGraph

variable {V E : Type*} [Fintype V] {D : DGraph V E} {n : ℕ} {f : ℕ → V}

theorem CyclicOrder.next (h : D.CyclicOrder n f) (ord : D.order = n) (big : 3 ≤ n)
    (g : D.LongCycles n) (i : ℕ) {y} (a : D.Arc (f i) y) :
    y = f (i+1) ∨ y = f (i+2) := by
  have t := h.shift i
  obtain ⟨e,eq⟩ := t.equiv ord big g
  obtain ⟨j,rfl⟩ := e.surjective y
  rw [eq] at a ⊢
  have pos : 0 < j.val := by
    by_contra! bad
    simp only [Nat.eq_zero_of_le_zero bad,add_zero] at a
    have := D.long_return g Nat.one_pos (D.walk_one.mpr a)
    omega
  rcases t.successor g 0 j.val pos (by omega) a with l|l
  · left;rw [l]
  · right;rw [l]

theorem CyclicOrder.chord (h : D.CyclicOrder n f) (ord : D.order = n) (big : 3 ≤ n)
    (g : D.LongCycles n) (p : D.Primitive) :
    ∃ i, D.Arc (f i) (f (i+2)) := by
  by_contra! absent
  have only (k i : ℕ) (y) (w : D.WalkAt (f i) y k) : y = f (i+k) := by
    induction k generalizing i with
    | zero => exact (D.walk_zero_iff.mp w).symm
    | succ k ih =>
      obtain ⟨z,a,q⟩ := D.walk_succ.mp w
      have u : z = f (i+1) := (h.next ord big g i a).resolve_right (fun e => absent i (e ▸ a))
      subst z
      rw [ih _ q,show i+1+k = i+(k+1) by omega]
  obtain ⟨k,_,w⟩ := p
  have eq := (only k 0 _ (w _ (f 0))).trans (only k 0 _ (w _ (f 1))).symm
  have a := h.step 0
  rw [zero_add,← eq] at a
  have := D.long_return g Nat.one_pos (D.walk_one.mpr a)
  omega

theorem CyclicOrder.align (h : D.CyclicOrder n f) (ord : D.order = n) (big : 4 ≤ n)
    (g : D.LongCycles n) (p : D.Primitive) :
    ∃ u, D.CyclicOrder n u ∧ D.Arc (u (n-1)) (u 1) ∧ ¬D.Arc (u 0) (u 2) := by
  obtain ⟨i,a⟩ := h.chord ord (by omega) g p
  have choose : ∃ j, D.Arc (f j) (f (j+2)) ∧ ¬D.Arc (f (j+1)) (f (j+3)) := by
    by_cases b : D.Arc (f (i+1)) (f (i+3))
    · exact ⟨i+1,b,h.separated g i (i+2) le_rfl (by omega) a⟩
    exact ⟨i,a,b⟩
  obtain ⟨j,b,c⟩ := choose
  refine ⟨_,h.shift (j+1),?_,c⟩
  rw [show j+1+(n-1) = j+n by omega,h.period]
  exact b

open ExtremalPowers

theorem CyclicOrder.labels {r : ℕ} (h : D.CyclicOrder (r+2) f) (ord : D.order = r+2)
    (big : 4 ≤ r+2) (g : D.LongCycles (r+2))
    (last : D.Arc (f (r+1)) (f 1)) (start : ¬ D.Arc (f 0) (f 2)) :
    ∃ (b : Bool) (e : Point r ≃ V), ∀ i j, (G r b).Arc i j ↔ D.Arc (e i) (e j) := by
  classical
  obtain ⟨e,eq⟩ := h.equiv ord (by omega) g
  let b := decide (D.Arc (f r) (f 0))
  have flag : b = true ↔ D.Arc (f r) (f 0) := decide_eq_true_iff
  have zero : f (r+2) = f 0 := by simpa using h.period 0
  have one : f (r+1+2) = f 1 := by rw [show r+1+2 = 1+(r+2) by omega,h.period]
  refine ⟨b,e,fun i j => ?_⟩
  rw [ExtremalPowers.arc,eq,eq,flag]
  have identify (k : ℕ) (hk : k < r+2) (a : f j.val = f k) : j.val = k := by
    have u := eq ⟨k,hk⟩
    exact congrArg Fin.val (e.injective ((eq _).trans (a.trans u.symm)))
  constructor
  · rintro (l|⟨l,z|z⟩|⟨a,l,z⟩)
    · rw [l];exact h.step _
    · rw [l,z,← zero];exact h.step _
    · rw [l,z];exact last
    · rw [l,z];exact a
  intro a
  rcases h.next ord (by omega) g i.val a with l|l
  · by_cases top : i.val = r+1
    · rw [top,zero] at l
      exact .inr (.inl ⟨top,.inl (identify 0 (by omega) l)⟩)
    exact .inl (identify _ (by omega) l)
  by_cases top : i.val = r+1
  · rw [top,one] at l
    exact .inr (.inl ⟨top,.inr (identify 1 (by omega) l)⟩)
  by_cases pen : i.val = r
  · rw [pen,zero] at l
    rw [pen,l] at a
    exact .inr (.inr ⟨a,pen,identify 0 (by omega) l⟩)
  rw [l] at a
  by_cases lo : i.val = 0
  · rw [lo] at a
    exact (start a).elim
  exact (h.separated g i.val (r+1) (by omega) (by omega) a (by rwa [one])).elim

variable (D)

theorem extremal_classification {r : ℕ} (ord : D.order = r+2) (big : 4 ≤ r+2)
    (g : D.LongCycles (r+2)) (p : D.Primitive) :
    ∃ (b : Bool) (e : Point r ≃ V), ∀ i j, (G r b).Arc i j ↔ D.Arc (e i) (e j) := by
  obtain ⟨_,h⟩ := D.cyclic_sequence (by omega) (D.full_length p ord (by omega) g)
  obtain ⟨_,u,l,s⟩ := h.align ord big g p
  exact u.labels ord big g l s

theorem largest_exponents {r : ℕ} (ord : D.order = r+2) (big : 4 ≤ r+2)
    (g : D.LongCycles (r+2)) (p : D.Primitive) :
    D.exponent = (r+1)^2 ∨ D.exponent = (r+1)^2+1 := by
  obtain ⟨b,e,h⟩ := D.extremal_classification ord big g p
  rw [← ((G _ _).exponent_equiv D e h).2]
  cases b
  · exact .inr (le_antisymm (upper_A r) (lower_A r))
  exact .inl (le_antisymm (upper_B r) (lower_B r))

theorem exponent_gap (p : D.Primitive) (big : 2 ≤ D.order) :
    D.exponent ≤ D.order+(D.order-2)^2 ∨ (D.order-1)^2 ≤ D.exponent := by
  obtain ⟨r,ord⟩ := Nat.exists_eq_add_of_le' big
  by_cases small : D.order ≤ 3
  · rcases show D.order = 2 ∨ D.order = 3 by omega with s|s <;> rw [s] <;> norm_num <;> omega
  by_cases h : D.LongCycles (r+2)
  · right
    rw [ord,show r+2-1 = r+1 by omega]
    rcases D.largest_exponents ord (by omega) h p with e|e <;> omega
  unfold LongCycles at h
  push Not at h
  obtain ⟨i,c,lt⟩ := h
  left
  apply (D.dulmage_mendelsohn p big c).trans
  rw [pow_two]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem extremal_isomorphic {r : ℕ} (ord : D.order = r+2) (big : 4 ≤ r+2)
    (g : D.LongCycles (r+2)) (p : D.Primitive) (inj : Function.Injective D.ends) :
    ∃ b, (G r b).Isomorphic D := by
  obtain ⟨b,e,h⟩ := D.extremal_classification ord big g p
  exact ⟨b,(DGraph.iso_iff (Matrices.associated_injective _) inj).mpr ⟨e,h⟩⟩

abbrev completeFour := Matrices.diagram fun i j : Fin 4 => decide (i ≠ j)

theorem complete_four_arc (i j) : completeFour.Arc i j ↔ i ≠ j := by
  simp [completeFour,Matrices.diagram_arc]

theorem complete_four_counterexample : completeFour.Complete ∧ completeFour.Strong ∧
    completeFour.Primitive ∧ completeFour.exponent = 2 ∧
    Chain.CycleLength completeFour.step 3 ∧ ∀ b, ¬(G 2 b).Isomorphic completeFour := by
  have full : completeFour.AllAt 2 := by
    intro x y
    obtain ⟨u,a,b⟩ := (show ∀ i j : Fin 4, ∃ k, i ≠ k ∧ k ≠ j by decide) x y
    exact completeFour.walk_succ.mpr
      ⟨u,(complete_four_arc _ _).mpr a,completeFour.walk_one.mpr ((complete_four_arc _ _).mpr b)⟩
  have p : completeFour.Primitive := ⟨2,by decide,full⟩
  have e : completeFour.exponent = 2 :=
    completeFour.exponent_eq (by decide) full fun _ h =>
      (complete_four_arc _ _).mp (completeFour.walk_one.mp (h 0 0)) rfl
  refine ⟨⟨⟨?_,Matrices.associated_injective _⟩,fun _ _ => (complete_four_arc _ _).mpr⟩,
    completeFour.primitive_strong p,p,e,?_,?_⟩
  · intro a ha
    exact (complete_four_arc _ _).mp
      (show completeFour.Arc (completeFour.tail a) (completeFour.head a) from ⟨a,rfl⟩) ha
  · obtain ⟨a,x⟩ := (complete_four_arc 0 1).mpr (by decide)
    obtain ⟨b,y⟩ := (complete_four_arc 1 2).mpr (by decide)
    obtain ⟨c,z⟩ := (complete_four_arc 2 0).mpr (by decide)
    refine ⟨0,.cons a x (.cons b y (.cons c z (.nil _))),completeFour.directed_cycle _
      (Nat.succ_pos _) ?_,rfl⟩
    change ([1,2,0] : List (Fin 4)).Nodup
    decide
  rintro b ⟨iso⟩
  have exp := ((G 2 b).exponent_equiv completeFour iso.vertex iso.arc).2.trans e
  cases b
  · exact (by decide : ¬(2+1)^2+1 ≤ 2) ((lower_A 2).trans exp.le)
  exact (by decide : ¬(2+1)^2 ≤ 2) ((lower_B 2).trans exp.le)

end Xu.DGraph

namespace Xu.Matrices

theorem exponent_gap {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) (h : Primitive A) (n : 2 ≤ Fintype.card V) :
    exponent A ≤ Fintype.card V+(Fintype.card V-2)^2 ∨ (Fintype.card V-1)^2 ≤ exponent A := by
  rw [exponent_eq _ h.1 (associated_matches A)]
  exact (associated A).exponent_gap ((primitive_iff _ h.1 (associated_matches A)).mp h) n

end Xu.Matrices
