import XuGraph.Chapter01.GraphSpectrum

namespace Xu.UGraph
open Matrix Finset Spectrum

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (G : UGraph V E) {d : ℕ}

theorem moore_two_order (h : G.Moore d 2) (hd : 1 ≤ d) : Fintype.card V = d^2+1 := by
  change G.order = _
  rw [h.2]
  simp [undirectedMoore,sum_range_succ,add_comm 1 (d-1),Nat.sub_add_cancel hd,pow_two,add_comm]

theorem two_steps_pos (h : G.diameter ≤ (2:ℕ)) {x y : V} (ne : x ≠ y) :
    1 ≤ (G.adjMatrix ^ 2 + G.adjMatrix) x y := by
  obtain ⟨p,le⟩ := Chain.distance_le_iff.mp (Chain.diameter_le.mp h x y)
  rw [Matrix.add_apply]
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ z _ e a q =>
    cases q with
    | nil =>
      exact (show 1 ≤ G.adjMatrix x y from (G.adj_pos _ _).mpr ⟨e,a⟩).trans (Nat.le_add_left _ _)
    | @cons _ w _ f b r =>
      change r.length + 1 + 1 ≤ 2 at le
      have eq := r.zero_endpoints (by omega)
      subst y
      rw [pow_two,mul_apply]
      exact (Nat.succ_le_of_lt (Nat.mul_pos ((G.adj_pos x z).mpr ⟨e,a⟩) ((G.adj_pos z w).mpr ⟨f,b⟩))).trans
        ((single_le_sum (f := fun i => G.adjMatrix x i * G.adjMatrix i w)
          (fun _ _ => Nat.zero_le _) (mem_univ z)).trans (Nat.le_add_right _ _))

theorem diagonal_two (x : V) : G.degree x ≤ (G.adjMatrix ^ 2) x x := by
  rw [← G.adj_row,pow_two,mul_apply]
  exact sum_le_sum fun i _ => by rw [G.adjMatrix_symm i x];exact Nat.le_mul_self _

theorem row_two (hd : G.maxDegree = d) (x : V) :
    ∑ y, (G.adjMatrix ^ 2 + G.adjMatrix) x y ≤ G.degree x * d + G.degree x := by
  simp only [Matrix.add_apply,pow_two,mul_apply,sum_add_distrib,G.adj_row]
  rw [sum_comm,← G.adj_row x,sum_mul]
  apply Nat.add_le_add_right
  exact sum_le_sum fun i _ => by
    rw [← mul_sum,G.adj_row]
    exact Nat.mul_le_mul_left _ ((show G.degree i ≤ G.maxDegree from
      le_sup' _ (mem_univ i)).trans hd.le)

theorem moore_two_entries (h : G.Moore d 2) (hd : 1 ≤ d) (x : V) :
    G.degree x = d ∧ ∀ y, (G.adjMatrix ^ 2 + G.adjMatrix) x y = if x = y then d else 1 := by
  let f := fun y => if x = y then G.degree x else 1
  have low (y) (_ : y ∈ (univ : Finset V)) :
      f y ≤ (G.adjMatrix ^ 2 + G.adjMatrix) x y := by
    unfold f
    split
    next eq =>
      subst y
      exact (G.diagonal_two x).trans (Nat.le_add_right _ _)
    next ne => exact G.two_steps_pos h.1.2 ne
  have total : ∑ y, f y = d^2 + G.degree x := by
    rw [← sum_erase_add _ _ (mem_univ x)]
    have e : ∑ y ∈ univ.erase x, f y = ∑ _y ∈ (univ : Finset V).erase x, 1 :=
      sum_congr rfl fun y m => if_neg (Ne.symm (mem_erase.mp m).1)
    rw [e,sum_const,card_erase_of_mem (mem_univ x),card_univ,G.moore_two_order h hd]
    simp [f]
  have up := G.row_two h.1.1 x
  have le := (sum_le_sum low).trans up
  rw [total,pow_two] at le
  have deg := le_antisymm ((show G.degree x ≤ G.maxDegree from
    le_sup' _ (mem_univ x)).trans h.1.1.le)
    (Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right le) hd)
  have eq := (sum_eq_sum_iff_of_le low).mp (le_antisymm (sum_le_sum low)
    (up.trans (by rw [total,deg,pow_two])))
  exact ⟨deg,fun y => by simpa [f,deg] using (eq y (mem_univ y)).symm⟩

theorem moore_two_regular (h : G.Moore d 2) (hd : 1 ≤ d) : G.Regular d :=
  fun x => (G.moore_two_entries h hd x).1

theorem moore_two_diagonal (h : G.Moore d 2) (hd : 1 ≤ d) (x : V) :
    G.adjMatrix x x = 0 := by
  have eq := (G.moore_two_entries h hd x).2 x
  rw [Matrix.add_apply,if_pos rfl] at eq
  have le := G.diagonal_two x
  rw [G.moore_two_regular h hd x] at le
  omega

theorem moore_two_simple (h : G.Moore d 2) (hd : 1 ≤ d) : G.Simple := by
  have diag (e) (x) (he : G.ends e = s(x,x)) : False :=
    ((G.adj_pos x x).mpr ⟨e,he⟩).ne' (G.moore_two_diagonal h hd x)
  constructor
  · intro e loop
    unfold Loop at loop
    generalize he : G.ends e = a at loop
    induction a using Sym2.inductionOn with
    | _ x y =>
      obtain rfl := Sym2.mk_isDiag_iff.mp loop
      exact diag e _ he
  intro e f eq
  generalize he : G.ends e = a at eq
  induction a using Sym2.inductionOn with
  | _ x y =>
    have ne : x ≠ y := fun t => diag e x (t.symm ▸ he)
    have bound := (G.moore_two_entries h hd x).2 y
    rw [Matrix.add_apply,if_neg ne] at bound
    have le : G.adjMatrix x y ≤ 1 := by omega
    simp only [adjMatrix,Matrix.of_apply,if_neg ne,← card_filter] at le
    exact card_le_one_iff.mp le (mem_filter.mpr ⟨mem_univ e,he⟩)
      (mem_filter.mpr ⟨mem_univ f,eq.symm⟩)

theorem moore_two_matrix (h : G.Moore d 2) (hd : 1 ≤ d) :
    liftNat G.adjMatrix ^ 2 + liftNat G.adjMatrix -
      ((d : ℂ) - 1) • (1 : Matrix V V ℂ) = J V := by
  ext x y
  have eq := (G.moore_two_entries h hd x).2 y
  rw [Matrix.add_apply] at eq
  rw [Matrix.sub_apply,Matrix.add_apply,lift_power,lift_entry,← Nat.cast_add,eq,smul_apply,
    smul_eq_mul,Matrix.one_apply,J,of_apply]
  split <;> simp

end Xu.UGraph
