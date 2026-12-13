import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Xu.UGraph
namespace DegreeRace
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {A S T : Finset E}
  {U W : Finset (Finset E)} {a b d n q r t L : ℕ}

def level (A S : Finset E) := (A ∩ S).card

def Next (A S T : Finset E) := ∃ e ∈ A \ S, insert e S = T

omit [Fintype E] in
theorem Next.jump (h : Next A S T) : level A T = level A S + 1 := by
  obtain ⟨e,p,rfl⟩ := h
  obtain ⟨i,j⟩ := mem_sdiff.mp p
  rw [level,level,inter_insert_of_mem i,card_insert_of_notMem]
  exact fun a => j (mem_inter.mp a).2

omit [Fintype E] in
theorem above : bipartiteAbove (Next A) W S ⊆ (A \ S).image (fun e => insert e S) :=
  fun _ h => mem_image.mpr ((mem_bipartiteAbove _).mp h).2

omit [Fintype E] in
theorem below : bipartiteBelow (Next A) U T ⊆ (A ∩ T).image (fun e => T.erase e) := by
  intro S h
  obtain ⟨e,p,rfl⟩ := ((mem_bipartiteBelow _).mp h).2
  obtain ⟨i,j⟩ := mem_sdiff.mp p
  exact mem_image.mpr ⟨e,mem_inter.mpr ⟨i,mem_insert_self ..⟩,erase_insert j⟩

omit [Fintype E] in
theorem rises (lo : ∀ S ∈ U, level A S ≤ b)
    (expand : ∀ S ∈ U, ∀ T, Next A S T → T ∈ W)
    (hi : ∀ T ∈ W, level A T ≤ b+1) :
    U.card * (A.card-b) ≤ W.card * (b+1) := by
  apply card_mul_le_card_mul (Next A)
  · intro S s
    have t := lo S s
    unfold level at t
    have p := card_inter_add_card_sdiff A S
    refine le_trans (by omega : A.card-b ≤ (A \ S).card)
      (card_le_card_of_injOn (fun e => insert e S) ?_ ?_)
    · exact fun e i => (mem_bipartiteAbove _).mpr
        ⟨expand _ s _ ⟨e,i,rfl⟩,e,i,rfl⟩
    intro i a j _ h
    change insert i S = insert j S at h
    exact (mem_insert.mp (h ▸ mem_insert_self i S : i ∈ insert j S)).resolve_right
      (mem_sdiff.mp a).2
  exact fun T p => (card_le_card below).trans (card_image_le.trans (hi T p))

def high (A : Finset E) (d : ℕ) : Finset (Finset E) := univ.filter (fun S => d ≤ level A S)

@[simp] theorem high_iff : S ∈ high A d ↔ d ≤ level A S := by simp [high]

theorem falls (A : Finset E) (d : ℕ) :
    (high A (d+1)).card * (d+1) ≤ (high A d).card * (A.card-d) := by
  apply card_mul_le_card_mul' (Next A)
  · intro T p
    refine le_trans (high_iff.mp p) (card_le_card_of_injOn (fun e => T.erase e) ?_ ?_)
    · intro e t
      have i := mem_inter.mp t
      have r : Next A (T.erase e) T :=
        ⟨e,mem_sdiff.mpr ⟨i.1,notMem_erase _ _⟩,insert_erase i.2⟩
      exact (mem_bipartiteBelow _).mpr ⟨high_iff.mpr
        (Nat.le_of_succ_le_succ ((high_iff.mp p).trans r.jump.le)),r⟩
    intro e t f _ w
    change T.erase e = T.erase f at w
    by_contra n
    have q : e ∈ T.erase f := mem_erase.mpr ⟨n,(mem_inter.mp t).2⟩
    rw [← w] at q
    exact notMem_erase _ _ q
  intro S p
  have t := high_iff.mp p
  unfold level at t
  have h := card_inter_add_card_sdiff A S
  exact (card_le_card above).trans (card_image_le.trans (by omega))

theorem high_anti (A : Finset E) (t : a ≤ b) : high A b ⊆ high A a :=
  fun _ m => high_iff.mpr (t.trans (high_iff.mp m))

end DegreeRace
end Xu.UGraph
