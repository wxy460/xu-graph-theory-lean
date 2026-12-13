import XuGraph.Chapter06.DegreeLayers

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

def moved (p : Perm E) := univ.filter (fun x => p x ≠ x)

@[simp] theorem mem_moved {x : E} : x ∈ moved p ↔ p x ≠ x := by simp [moved]

omit [Fintype E] [DecidableEq E] in
theorem separated (p : Perm E) (A : Finset E)
    (b : ∀ x ∈ A, p x ≠ x) :
    ∃ S : Finset E, S ⊆ A ∧ (∀ x ∈ S, p x ∉ S) ∧ A.card ≤ 3*S.card := by
  classical
  induction A using strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨x,r⟩ := h
      let B := A \ {x,p x,p.symm x}
      have d : B ⊂ A := ⟨sdiff_subset,fun l => (mem_sdiff.mp (l r)).2 (by simp)⟩
      obtain ⟨S,sub,u,m⟩ := ih B d (fun y a => b y (d.1 a))
      have t : ¬ (x ∈ S ∨ p x ∈ S ∨ p.symm x ∈ S) := by
        rintro (l|l|l) <;> exact (mem_sdiff.mp (sub l)).2 (by simp)
      refine ⟨insert x S,insert_subset r (sub.trans d.1),?_,?_⟩
      · intro y j g
        rcases mem_insert.mp j with rfl|f
        · exact (mem_insert.mp g).elim (b y r) fun w => t (Or.inr (Or.inl w))
        rcases mem_insert.mp g with e|e
        · exact t (Or.inr (Or.inr (by rwa [← e,p.symm_apply_apply])))
        exact u y f e
      rw [card_insert_of_notMem (show x ∉ S from fun j => t (.inl j))]
      have w : A.card ≤ B.card + ({x,p x,p.symm x} : Finset E).card := card_le_card_sdiff_add_card
      have i := card_insert_le x ({p x,p.symm x} : Finset E)
      have f := card_insert_le (p x) ({p.symm x} : Finset E)
      have y := card_singleton (p.symm x)
      omega
    exact ⟨∅,by simp,by simp,by simp [not_nonempty_iff_eq_empty.mp h]⟩

def fixes (p : Perm E) (S : Finset E) := S.map p.toEmbedding = S

omit [Fintype E] [DecidableEq E] in
theorem fixes.at_image (h : fixes p S) (x : E) : p x ∈ S ↔ x ∈ S :=
  calc
    p x ∈ S ↔ p x ∈ S.map p.toEmbedding := by rw [show S.map p.toEmbedding = S from h]
    _ ↔ x ∈ S := mem_map' _

noncomputable def fixed (p : Perm E) := univ.filter (fixes p)

omit [DecidableEq E] in
@[simp] theorem fixed_iff : S ∈ fixed p ↔ fixes p S :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem many_free (s : ∀ x ∈ A, p x ∉ A) :
    (fixed p).card * 2^A.card ≤ Fintype.card (Finset E) := by
  rw [← card_powerset,← card_product]
  rw [← Fintype.card_coe]
  refine Fintype.card_le_of_injective (fun w : ↥(fixed p ×ˢ A.powerset) =>
    (w.val.1 \ A) ∪ w.val.2) ?_
  intro u v h
  obtain ⟨f,m⟩ := mem_product.mp u.property
  obtain ⟨g,l⟩ := mem_product.mp v.property
  have outer (x : E) (i : x ∉ A) : x ∈ u.val.1 ↔ x ∈ v.val.1 := by
    have a : x ∉ u.val.2 := fun b => i (mem_powerset.mp m b)
    have b : x ∉ v.val.2 := fun j => i (mem_powerset.mp l j)
    simpa [i,a,b] using (show x ∈ (u.val.1 \ A) ∪ u.val.2 ↔
      x ∈ (v.val.1 \ A) ∪ v.val.2 from iff_of_eq (congrArg (fun Z => x ∈ Z) h))
  refine Subtype.ext (Prod.ext (Finset.ext fun x => ?_) (Finset.ext fun x => ?_))
  · by_cases i : x ∈ A
    · rw [← (fixed_iff.mp f).at_image x,← (fixed_iff.mp g).at_image x]
      exact outer (p x) (s x i)
    exact outer x i
  by_cases i : x ∈ A
  · simpa [i] using (show x ∈ (u.val.1 \ A) ∪ u.val.2 ↔
      x ∈ (v.val.1 \ A) ∪ v.val.2 from iff_of_eq (congrArg (fun Z => x ∈ Z) h))
  exact iff_of_false (fun b => i (mem_powerset.mp m b)) (fun b => i (mem_powerset.mp l b))

theorem fixed_bound (h : 3*q ≤ (moved p).card) :
    (fixed p).card * 2^q ≤ Fintype.card (Finset E) := by
  obtain ⟨A,_,s,l⟩ := separated p (moved p) fun _ i => mem_moved.mp i
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) (many_free s)

end DegreeRace

end Xu.UGraph
