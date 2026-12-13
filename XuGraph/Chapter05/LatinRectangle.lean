import XuGraph.Chapter05.Matching
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation

namespace Xu
open Finset
variable {A : Type*} {r s n : ℕ} {Q : Fin r → Fin s → A}

def LatinRectangle (n : ℕ) (Q : Fin r → Fin s → A) :=
  Nat.card A = n ∧ r ≤ n ∧ s ≤ n ∧
  (∀ i, Function.Injective (Q i)) ∧ ∀ j, Function.Injective (fun i => Q i j)

def LatinSquare (Q : Fin n → Fin n → A) := LatinRectangle n Q

def ExtendsRows (a : r ≤ n) (Q : Fin r → Fin n → A) (R : Fin n → Fin n → A) :=
  ∀ i : Fin r, R (i.castLE a) = Q i

namespace LatinRectangle

theorem regular_choice {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (N : X → Finset Y) (k : ℕ) (p : 0 < k) (left : ∀ x, (N x).card = k)
    (right : ∀ y, (univ.filter (fun x => y ∈ N x)).card = k) :
    ∃ f : X → Y, Function.Injective f ∧ ∀ x, f x ∈ N x := by
  apply (hall N).mpr
  intro S
  let T := S.biUnion N
  have eq (x) (h : x ∈ S) : ∑ y ∈ T, (if y ∈ N x then 1 else 0 : ℕ) = k := by
    rw [← card_filter,← left x]
    congr 1
    ext y
    exact mem_filter.trans (and_iff_right_of_imp fun t => mem_biUnion.mpr ⟨x,h,t⟩)
  have b : S.card * k ≤ T.card * k := calc
    _ = ∑ x ∈ S, ∑ y ∈ T, (if y ∈ N x then 1 else 0 : ℕ) := by
      rw [sum_congr rfl eq,sum_const,smul_eq_mul]
    _ = ∑ y ∈ T, ∑ x ∈ S, (if y ∈ N x then 1 else 0 : ℕ) := sum_comm
    _ ≤ ∑ y ∈ T, ∑ x, (if y ∈ N x then 1 else 0 : ℕ) :=
      sum_le_sum (fun _ _ => sum_le_sum_of_subset (subset_univ _))
    _ = _ := by simp only [← card_filter,right,sum_const,smul_eq_mul]
  exact Nat.le_of_mul_le_mul_right b p

variable {P : Fin r → Fin n → A} [Finite A]

theorem add_row (h : LatinRectangle n P) (a : r < n) :
    ∃ T : Fin (r+1) → Fin n → A, LatinRectangle n T ∧ ∀ i : Fin r, T i.castSucc = P i := by
  classical
  letI := Fintype.ofFinite A
  let N (j : Fin n) := (univ.image (fun i => P i j))ᶜ
  have size : Fintype.card A = n := (Nat.card_eq_fintype_card.symm).trans h.1
  have left (j) : (N j).card = n-r := by
    unfold N
    rw [card_compl,card_image_of_injective _ (h.2.2.2.2 j),card_univ,
      Fintype.card_fin,size]
  have full (i) : Function.Bijective (P i) :=
    (Fintype.bijective_iff_injective_and_card (P i)).mpr
      ⟨h.2.2.2.1 i,(Fintype.card_fin _).trans size.symm⟩
  have right (y) : (univ.filter (fun j => y ∈ N j)).card = n-r := by
    let f (i : Fin r) := (Equiv.ofBijective _ (full i)).symm y
    have e (i) : P i (f i) = y := (Equiv.ofBijective _ (full i)).apply_symm_apply _
    have inj : Function.Injective f := by
      intro i j g
      apply h.2.2.2.2 (f j)
      exact (show P i (f j) = y by rw [← g,e]).trans (e j).symm
    have b : univ.filter (fun j => y ∈ N j) = (univ.image f)ᶜ := by
      ext j
      simp only [mem_filter,mem_univ,true_and,N,mem_compl,mem_image]
      apply not_congr
      exact ⟨fun ⟨i,t⟩ => ⟨i,h.2.2.2.1 i ((e i).trans t.symm)⟩,
        by rintro ⟨i,rfl⟩;exact ⟨i,e i⟩⟩
    rw [b,card_compl,card_image_of_injective _ inj,card_univ,Fintype.card_fin,Fintype.card_fin]
  obtain ⟨f,t,g⟩ := regular_choice N _ (Nat.sub_pos_of_lt a) left right
  let R : Fin (r+1) → Fin n → A := Fin.snoc P f
  have u (i : Fin r) : R i.castSucc = P i := Fin.snoc_castSucc _ _ _
  have v : R (Fin.last r) = f := Fin.snoc_last _ _
  refine ⟨R,⟨h.1,a,le_rfl,?_,?_⟩,u⟩
  · intro i
    cases i using Fin.lastCases with
    | last => rw [v];exact t
    | cast i => rw [u];exact h.2.2.2.1 i
  intro j
  have b : (fun i => R i j) = (Fin.snoc (fun i => P i j) (f j) : Fin (r+1) → A) := by
    ext i
    cases i using Fin.lastCases <;> simp [u,v]
  rw [b,Fin.snoc_injective_iff]
  exact ⟨h.2.2.2.2 j,fun ⟨i,k⟩ => mem_compl.mp (g j) (mem_image.mpr ⟨i,mem_univ _,k⟩)⟩

theorem complete (h : LatinRectangle n P) :
    ∃ T : Fin n → Fin n → A, LatinSquare T ∧ ExtendsRows h.2.1 P T := by
  have a := h.2.1
  induction a using Nat.decreasingInduction with
  | self => exact ⟨P,h,fun _ => rfl⟩
  | of_succ r a ih =>
    obtain ⟨T,j,b⟩ := h.add_row a
    obtain ⟨R,w,q⟩ := ih j
    exact ⟨R,w,fun i => (q i.castSucc).trans (b i)⟩

end LatinRectangle
end Xu
