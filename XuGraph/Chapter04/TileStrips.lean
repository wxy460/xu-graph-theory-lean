import XuGraph.Chapter04.TileBalance

namespace Xu.Tiling.Squared
open Finset
open scoped Classical
noncomputable section
variable {E V : Type*} [Fintype E] (R : Squared E)

def Above (i : E) (x : ℝ) := (R.tile i).left ≤ x ∧ x < (R.tile i).right

theorem above_left (i) : R.Above i (R.tile i).left :=
  ⟨le_rfl,lt_add_of_pos_right _ (R.side_pos i)⟩

def column (S : Finset E) (x y : ℝ) := ∑ i ∈ S, (R.tile i).X x * (R.tile i).Y y

theorem column_one {S : Finset E} {i} (m : i ∈ S) {x y} (h : (R.tile i).Inside x y) :
    R.column S x y = 1 := by
  rw [column,sum_eq_single_of_mem i m]
  · rw [Tile.footprint _ (R.side_pos i),if_pos h]
  intro j _ n
  rw [Tile.footprint _ (R.side_pos j),if_neg]
  exact fun q => n (R.tiling.disjoint (mem_univ _) (mem_univ _) q h)

theorem column_zero {S : Finset E} {x y} (h : ∀ i ∈ S, ¬ (R.tile i).Inside x y) :
    R.column S x y = 0 :=
  sum_eq_zero fun i m => by rw [Tile.footprint _ (R.side_pos i),if_neg (h i m)]

def Strip (S : Finset E) (a b : ℝ) :=
  a < b ∧ ∀ i ∈ S, ∀ x, R.Above i x → ∀ y, R.column S x y = band a b y

theorem strip_fits {S : Finset E} {a b} (h : R.Strip S a b) {i} (m : i ∈ S) :
    a ≤ (R.tile i).top ∧ (R.tile i).bottom ≤ b := by
  have test (y : ℝ) (d : (R.tile i).top ≤ y) (e : y < (R.tile i).bottom) :
      a ≤ y ∧ y < b := by
    have c := h.2 i m _ (R.above_left i) y
    rw [R.column_one m ⟨le_rfl,(R.above_left i).2,d,e⟩,band_eq h.1.le] at c
    exact of_not_not fun n => one_ne_zero (c.trans (if_neg n))
  have p := test _ le_rfl (lt_add_of_pos_right _ (R.side_pos i))
  exact ⟨p.1,le_of_not_gt fun q => (test b p.2.le q).2.false⟩

theorem strip_rectangle {S : Finset E} {a b l r : ℝ} (h : R.Strip S a b)
    (w : l < r) (k : ∀ i ∈ S, l ≤ (R.tile i).left ∧ (R.tile i).right ≤ r)
    (all : ∀ x, l ≤ x → x < r → ∃ i ∈ S, R.Above i x) :
    Tiles R.tile S l r a b := by
  refine ⟨w,h.1,fun i m => ⟨R.side_pos _,(k i m).1,(k i m).2,R.strip_fits h m⟩,?_⟩
  intro x y
  rw [band_eq w.le]
  split
  next s =>
    obtain ⟨i,m,e⟩ := all x s.1 s.2
    exact (h.2 i m x e y).trans (one_mul _).symm
  next n =>
    rw [zero_mul]
    exact R.column_zero fun i m d => n ⟨(k _ m).1.trans d.1,d.2.1.trans_le (k _ m).2⟩

namespace Wiring
variable {R} (L : R.Wiring V) [DecidableEq V] [Fintype V]

def flux (S : Finset E) (x : ℝ) (v : V) := ∑ i ∈ S, L.sign v (some i) * (R.tile i).X x

theorem test_flux (S : Finset E) (x : ℝ) (p : V → ℝ) :
    ∑ v, L.flux S x v * p v =
      ∑ i ∈ S, (R.tile i).X x * (p (L.graph.tail i) - p (L.graph.head i)) := by
  simp only [flux,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [sign,sub_mul,ite_mul,sum_sub_distrib,graph,DGraph.tail,DGraph.head,mul_sub]

theorem two_flux (S : Finset E) (x : ℝ) {u v : V}
    (h : ∀ w, w ≠ u → w ≠ v → L.flux S x w = 0) (p : V → ℝ) :
    ∑ w, L.flux S x w * p w = L.flux S x u * (p u - p v) := by
  have k : ∑ w, L.flux S x w = 0 := by simpa using L.test_flux S x (fun _ => 1)
  have eq : ∑ w, L.flux S x w * (p w - p v) = L.flux S x u * (p u - p v) := by
    rw [sum_eq_single_of_mem u (mem_univ _)]
    intro w _ d
    by_cases e : w = v
    · simp [e]
    rw [h w d e,zero_mul]
  simpa only [mul_sub,sum_sub_distrib,← sum_mul,k,zero_mul,sub_zero] using eq

theorem flux_column (S : Finset E) (x : ℝ) {u v : V}
    (h : ∀ w, w ≠ u → w ≠ v → L.flux S x w = 0) (y : ℝ) :
    R.column S x y = L.flux S x u * band (L.y u) (L.y v) y := by
  let p (w : V) := if L.y w ≤ y then (1 : ℝ) else 0
  change _ = _ * (p u - p v)
  rw [← L.two_flux S x h p,L.test_flux]
  simp only [column,p,L.y_tail,L.y_head,Tile.Y,band]

theorem two_strip {S : Finset E} (ne : S.Nonempty) {u v : V}
    (h : ∀ w, w ≠ u → w ≠ v → ∀ x, L.flux S x w = 0) (uv : L.y u ≤ L.y v) :
    R.Strip S (L.y u) (L.y v) := by
  have key (i : E) (m : i ∈ S) (x : ℝ) (hx : R.Above i x) :
      L.y u < L.y v ∧ L.flux S x u = 1 := by
    have a := L.flux_column S x (fun w d e => h w d e x) (R.tile i).top
    rw [R.column_one m ⟨hx.1,hx.2,le_rfl,lt_add_of_pos_right _ (R.side_pos i)⟩,band_eq uv] at a
    split at a
    next t => exact ⟨t.1.trans_lt t.2,by simpa using a.symm⟩
    simp at a
  obtain ⟨i,m⟩ := ne
  refine ⟨(key i m _ (R.above_left _)).1,fun j n x q y => ?_⟩
  rw [L.flux_column S x (fun w d e => h w d e x),(key j n x q).2,one_mul]

end Wiring
end
end Xu.Tiling.Squared
