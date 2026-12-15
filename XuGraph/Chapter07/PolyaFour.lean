import XuGraph.Chapter07.PolyaCount
import XuGraph.Chapter07.CayleyFour

namespace Xu
open Finset Equiv MulAction
open scoped Classical
noncomputable section

namespace Polya

variable {G X Y Z : Type*} [Group G] {R : Type*} [CommSemiring R]

namespace Four
open UGraph.DegreeRace

def ends (e : Fin 6) : Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] e

theorem distinct (e : Fin 6) : (ends e).1 ≠ (ends e).2 := by
  revert e
  decide

def edge (e : Fin 6) : Links 3 :=
  ⟨s((ends e).1,(ends e).2),distinct e⟩

theorem injective : Function.Injective edge := by
  have h : ∀ e f, ((ends e).1 = (ends f).1 ∧ (ends e).2 = (ends f).2 ∨
    (ends e).1 = (ends f).2 ∧ (ends e).2 = (ends f).1) → e = f := by decide
  exact fun _ _ eq => h _ _ (Sym2.eq_iff.mp (congrArg Subtype.val eq))

def pairs : Fin 6 ≃ Links 3 := Equiv.ofBijective edge
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨injective,by
    change Fintype.card (Fin 6) = Fintype.card (⊤ : SimpleGraph (Fin (3+1))).edgeSet
    rw [← SimpleGraph.edgeFinset_card,SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
      Fintype.card_fin,Fintype.card_fin]
    rfl⟩)

def index (a b : Fin 4) : Fin 6 :=
  if min a b = 0 then if max a b = 1 then 0 else if max a b = 2 then 1 else 2
  else if min a b = 1 then if max a b = 2 then 3 else 4 else 5

theorem recover : ∀ a b : Fin 4, a ≠ b →
    (ends (index a b)).1 = a ∧ (ends (index a b)).2 = b ∨
    (ends (index a b)).1 = b ∧ (ends (index a b)).2 = a := by decide

abbrev perm := Cayley.Four.element

def move (i : Fin 24) (e : Fin 6) := index (perm i (ends e).1) (perm i (ends e).2)

theorem moves (i : Fin 24) (e : Fin 6) :
    pairs (move i e) = rename (n := 3) (perm i) (pairs e) := by
  apply Subtype.ext
  exact Sym2.eq_iff.mpr (recover _ _ ((perm i).injective.ne (distinct e)))

def root (i : Fin 24) (e : Fin 6) :=
  min (min e (move i e)) (min (move i (move i e)) (move i (move i (move i e))))

set_option maxHeartbeats 2000000 in
theorem invariant : ∀ i e, root i (move i e) = root i e := by decide +kernel

def marks (i : Fin 24) := univ.image (root i)

def cycles (i : Fin 24) := (marks i).card

abbrev action (i : Fin 24) := rename (n := 3) (perm i)

def label (i : Fin 24) (e : Fin 6) := cycleAt (action i) (pairs e)

theorem next (i : Fin 24) (e : Fin 6) : label i (move i e) = label i e := by
  rw [label,moves]
  exact shifted _ _

theorem on_root (i : Fin 24) (e : Fin 6) : label i (root i e) = label i e := by
  have aux (a b : Fin 6) (f : label i a = label i e) (g : label i b = label i e) :
      label i (min a b) = label i e := by rcases min_choice a b with h | h <;> simp_all only
  apply aux
  · exact aux _ _ rfl (next i e)
  · apply aux <;> simp only [next]

theorem congruent (i : Fin 24) (e f : Fin 6) :
    label i e = label i f ↔ root i e = root i f := by
  constructor
  · intro h
    let w : Links 3 → Fin 6 := root i ∘ pairs.symm
    have same (x : Links 3) : w (action i x) = w x := by
      obtain ⟨e,rfl⟩ := pairs.surjective x
      simp only [action,← moves,w,Function.comp_apply,Equiv.symm_apply_apply,invariant]
    have := constant same ((cycle_eq _ _ _).mp h)
    simpa [w] using this
  intro h
  rw [← on_root i e,h,on_root]

def cycleMap (i : Fin 24) : ↥(marks i) ≃ Cycles (action i) :=
  Equiv.ofBijective (fun a => label i a.val) (by
    constructor
    · rintro ⟨a,ha⟩ ⟨b,hb⟩ h
      obtain ⟨u,_,rfl⟩ := mem_image.mp ha
      obtain ⟨v,_,rfl⟩ := mem_image.mp hb
      exact Subtype.ext ((congruent i u v).mp
        ((on_root i u).symm.trans (h.trans (on_root i v))))
    intro c
    obtain ⟨e,h⟩ := pairs.surjective c.out
    refine ⟨⟨root i e,mem_image_of_mem _ (mem_univ _)⟩,?_⟩
    change label i (root i e) = c
    rw [on_root,label,h]
    exact Quotient.out_eq _)

theorem count (i : Fin 24) : Nat.card (Cycles (action i)) = cycles i := by
  rw [← Nat.card_congr (cycleMap i),Nat.card_eq_fintype_card,Fintype.card_coe]
  rfl

def tally := (List.finRange 24).map fun i => 2 ^ cycles i

set_option maxHeartbeats 3000000 in
theorem total : tally.sum = 264 := by decide +kernel

theorem eleven : Nat.card (Models 3) = 11 := by
  have h := graphs 3
  rw [← Equiv.sum_comp Cayley.Four.numbering] at h
  change ∑ i : Fin 24, 2 ^ Nat.card (Cycles (action i)) = Nat.card (Models 3) * 24 at h
  simp only [count] at h
  have s : ∑ i : Fin 24, 2 ^ cycles i = 264 := by
    simpa [tally,← List.sum_toFinset _ (List.nodup_finRange _)] using total
  omega

end Four

end Polya

end
end Xu
