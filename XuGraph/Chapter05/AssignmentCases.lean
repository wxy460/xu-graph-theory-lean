import XuGraph.Chapter05.DiagonalList

namespace Xu.Assignment.Cases
open Finset

def original : Board 5 ℤ :=
  ![![3,5,5,4,1],![2,2,0,2,2],![2,4,4,1,0],![0,1,1,0,0],![1,2,1,3,3]]

def first : Board 5 ℤ :=
  ![![9,8,5,3,2],![6,7,8,6,9],![5,8,1,4,7],![7,7,0,3,6],![9,8,6,4,5]]

def second : Board 5 ℤ :=
  ![![3,2,1,2,3],![1,4,2,1,2],![5,1,2,3,1],![3,2,6,4,1],![1,2,3,1,2]]

def workers : Board 5 ℤ :=
  ![![3,4,1,2,2],![0,1,2,3,1],![0,5,5,1,3],![2,2,1,0,5],![1,4,2,1,3]]

def A : Board 5 ℤ :=
  ![![4,5,8,10,11],![7,6,5,7,4],![8,5,12,9,6],![6,6,13,10,7],![4,5,7,9,8]]

def B : Board 5 ℤ :=
  ![![9,8,0,0,0],![0,0,8,6,9],![0,8,0,4,7],![0,7,0,3,6],![9,8,6,4,0]]

abbrev I := Fin 5

def Extrema (w : Board 5 ℤ) (a lo hi : ℤ) (s t : ℕ) :=
  let up := (kuhnMunkres w).answer
  let down := (kuhnMunkres (transform a w)).answer
  MinWeight w down ∧ weight w down = lo ∧ MaxWeight w up ∧ weight w up = hi ∧
    {p | IsDiagonal p ∧ score w p = lo}.ncard = s ∧
    {p | IsDiagonal p ∧ score w p = hi}.ncard = t

theorem values {w : Board 5 ℤ} {a lo hi : ℤ} {s t : ℕ}
    (c : weight w (kuhnMunkres (transform a w)).answer = lo ∧
      weight w (kuhnMunkres w).answer = hi ∧
      (byValue w lo).length = s ∧ (byValue w hi).length = t) :
    Extrema w a lo hi s t :=
  ⟨minimum a w,c.1,(correct w).1,c.2.1,(score_count w lo).trans c.2.2.1,
    (score_count w hi).trans c.2.2.2⟩

def peak (w : Board 5 ℤ) := univ.sup' univ_nonempty fun i => univ.sup' univ_nonempty (w i)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem original_results : Extrema original (peak original) 4 14 2 10 :=
  values (by decide +kernel)

theorem first_results : Extrema first (peak first) 18 35 1 10 :=
  values (by decide +kernel)

theorem second_results : Extrema second (peak second) 5 19 2 3 :=
  values (by decide +kernel)

theorem workers_results : Extrema workers (peak workers) 5 20 4 1 :=
  values (by decide +kernel)

theorem A_results : Extrema A (peak A) 30 47 10 1 :=
  values (by decide +kernel)

theorem B_results : Extrema B (peak B) 0 35 2 10 :=
  values (by decide +kernel)

theorem matrices : transform 13 A = first := by
  funext i j
  revert i j
  decide +kernel

def prices : Label 5 ℤ := ⟨![0,2,0,-1,0],![9,8,6,4,7]⟩

theorem support : Feasible B prices ∧ total prices = 35 ∧
    ∀ e : Edge 5, Tight B prices e ↔ B e.1 e.2 ≠ 0 := by
  unfold Feasible Tight
  decide +kernel

theorem nonzero_iff {p : I → I} (h : IsDiagonal p) :
    score B p = 35 ↔ ∀ i, B i (p i) ≠ 0 := by
  have k := diagonal_iff.mpr h
  have b := k.sum prices
  rw [diagonal,sum_image (fun _ _ _ _ h => congrArg Prod.fst h),support.2.1] at b
  constructor
  · intro e i
    apply (support.2.2 (i,p i)).mp
    by_contra q
    have s : score B p < ∑ j, (prices.x j + prices.y (p j)) :=
      sum_lt_sum (fun j _ => support.1 _ _) ⟨i,mem_univ _,lt_of_le_of_ne
        (support.1 i (p i)) (Ne.symm q)⟩
    exact s.ne (e.trans b.symm)
  intro d
  exact (sum_congr rfl (fun i _ => ((support.2.2 (i,p i)).mpr (d i)).symm)).trans b

theorem nonzero_count : {p : I → I | IsDiagonal p ∧ ∀ i, B i (p i) ≠ 0}.ncard = 10 := by
  rw [show {p : I → I | IsDiagonal p ∧ ∀ i, B i (p i) ≠ 0} =
    {p | IsDiagonal p ∧ score B p = 35} from Set.ext fun p =>
      and_congr_right fun h => (nonzero_iff h).symm]
  exact B_results.2.2.2.2.2

theorem different :
    IsDiagonal (id : I → I) ∧ IsDiagonal (![1,0,2,3,4] : I → I) ∧
    score B id = 12 ∧ score B ![1,0,2,3,4] = 11 := by
  unfold IsDiagonal
  simp only [← Finite.injective_iff_bijective,Function.Injective]
  decide +kernel

end Xu.Assignment.Cases
