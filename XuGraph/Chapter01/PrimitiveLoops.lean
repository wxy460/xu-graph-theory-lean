import XuGraph.Chapter01.Wielandt
import XuGraph.Chapter01.MatrixBlocks
import XuGraph.Chapter01.Distance

namespace Xu
open scoped ENat
namespace DGraph
variable {V E : Type*} [Fintype V] (D : DGraph V E)

theorem primitive_loop (s : D.Strong) {x : V} (a : D.Arc x x) : D.Primitive :=
  D.primitive_of_period s (Nat.dvd_one.mp (D.closed_dvd (D.walk_one.mpr a)))

theorem loop_bound (s : D.Strong) {k : ℕ} (p : 0 < k) (m : k ≤ {x | D.Arc x x}.ncard)
    (n : 2 ≤ D.order) : D.Primitive ∧ D.exponent ≤ 2*D.order-k-1 := by
  obtain ⟨x,a⟩ := (Set.ncard_pos (Set.toFinite _)).mp (p.trans_le m)
  have h := D.primitive_loop s (x := x) a
  have le := Set.ncard_le_ncard (Set.subset_univ {x | D.Arc x x})
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at le
  change _ ≤ D.order at le
  have w := D.via_closed_walks h (s := 1) (by decide) p (by simpa only [walk_one] using m)
  rw [mul_one,show D.order-k+(D.order-1) = 2*D.order-k-1 by omega] at w
  exact ⟨h,D.exponent_le (by omega) w⟩

omit [Fintype V] in
theorem diameter_le_exponent (h : D.Primitive) : D.diameter ≤ D.exponent := by
  apply Chain.diameter_le.mpr
  intro x y
  obtain ⟨p,e⟩ := (D.exponent_spec h).2 x y
  exact Chain.distance_le_iff.mpr ⟨p,e.le⟩

theorem all_loops (s : D.Strong) (a : ∀ x, D.Arc x x) {d : ℕ} (hd : D.diameter = d) :
    D.exponent = max d 1 := by
  have h := D.primitive_loop s (a D.vertices.some)
  refine le_antisymm (D.exponent_le (by omega) ?_)
    (max_le (ENat.coe_le_coe.mp (hd.ge.trans (D.diameter_le_exponent h))) (D.exponent_spec h).1)
  intro x y
  obtain ⟨p,hp⟩ := Chain.distance_le_iff.mp (Chain.diameter_le.mp hd.le x y)
  have w : D.WalkAt x y p.length := ⟨p,rfl⟩
  have e := w.join ((D.walk_one.mpr (a y)).iterate (max d 1-p.length))
  rwa [mul_one, Nat.add_sub_of_le (hp.trans (le_max_left _ _))] at e

theorem loop_diameter (s : D.Strong) (a : ∀ x, D.Arc x x) (n : 2 ≤ D.order) :
    (D.exponent : ℕ∞) = D.diameter := by
  haveI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨x,y,ne⟩ := exists_pair_ne V
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (D.diameter_finite.mpr s)
  have p : 0 < d := by
    by_contra! bad
    have u := Chain.diameter_le.mp hd.ge x y
    rw [Nat.eq_zero_of_le_zero bad,Nat.cast_zero] at u
    exact ne (Chain.distance_zero.mp (le_antisymm u bot_le))
  rw [D.all_loops s a hd.symm,max_eq_left p,hd]

def singleLoop : DGraph Unit Unit := ⟨inferInstance,fun _ => ((),())⟩

theorem single_loop_exception : singleLoop.Strong ∧ (∀ x, singleLoop.Arc x x) ∧
    singleLoop.diameter = 0 ∧ singleLoop.exponent = 1 := by
  have s : singleLoop.Strong := fun _ _ => .refl
  have a : ∀ x, singleLoop.Arc x x := fun _ => ⟨(),rfl⟩
  have d : singleLoop.diameter = 0 := le_antisymm
    (Chain.diameter_le.mpr fun x _ => (Chain.distance_self singleLoop.step x).le) bot_le
  exact ⟨s,a,d,singleLoop.all_loops s a (d := 0) (by simpa)⟩

end DGraph
namespace Matrices
variable {V : Type*} (A : Matrix V V ℝ)

def Reducible :=
  ∃ f : V → Bool, Function.Surjective f ∧ ∀ x y, f x = true → f y = false → A x y = 0

def Irreducible := ¬Reducible A

theorem permutation_blocks [Fintype V] [DecidableEq V] (h : Reducible A) :
    ∃ f : V → Bool, Function.Surjective f ∧ ∀ i j,
      (permMatrix ℝ (MatrixBlocks.group f) * A * permMatrix ℝ (MatrixBlocks.group f).symm)
        (.inl i) (.inr j) = 0 := by
  obtain ⟨f,onto,k⟩ := h
  refine ⟨fun x => !f x,?_,fun i j => ?_⟩
  · intro b
    obtain ⟨x,hx⟩ := onto (!b)
    exact ⟨x,by simp [hx]⟩
  rw [perm_right,perm_left]
  exact k i.val j.val (by simpa using i.property) (by simpa using j.property)

variable [Nonempty V]

theorem irreducible_iff (h : Nonnegative A) : Irreducible A ↔ (associated A).Strong := by
  have e : Reducible A ↔ MatrixBlocks.Two (associated A).Arc (· ≤ ·) := by
    constructor
    · rintro ⟨f,hf,k⟩
      refine ⟨f,hf,fun x y a => ?_⟩
      have nz := ((associated_matches A x y).mpr a).ne'
      cases hx : f x <;> cases hy : f y <;> first | decide | exact absurd (k x y hx hy) nz
    rintro ⟨f,hf,k⟩
    refine ⟨f,hf,fun x y hx hy => le_antisymm (le_of_not_gt fun p => ?_) (h x y)⟩
    have le := k x y ((associated_matches A x y).mp p)
    rw [hx,hy] at le
    contradiction
  rw [Irreducible,e,MatrixBlocks.reducible,not_not]
  rfl

theorem diagonal_bound [Fintype V] [DecidableEq V] (h : Nonnegative A) (irr : Irreducible A)
    (n : 2 ≤ Fintype.card V) {k : ℕ} (pos : 0 < k) (le : k ≤ {x | A x x ≠ 0}.ncard) :
    Primitive A ∧ exponent A ≤ 2*Fintype.card V-k-1 := by
  rw [primitive_iff A h (associated_matches A),exponent_eq A h (associated_matches A)]
  apply (associated A).loop_bound ((irreducible_iff A h).mp irr) pos _ n
  exact le.trans (Set.ncard_le_ncard fun x hx =>
    (associated_matches A x x).mp ((h x x).lt_of_ne (Ne.symm hx)))

end Matrices
end Xu
