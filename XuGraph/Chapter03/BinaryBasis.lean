import XuGraph.Chapter03.DualSpaces

namespace Xu
open Finset
open scoped symmDiff
variable {ι E V : Type*} [DecidableEq E] {I J S : Finset ι} {B : ι → Finset E}

def occurrences (B : ι → Finset E) (S : Finset ι) (e : E) :=
  (S.filter (fun i => e ∈ B i)).card

def Thin (B : ι → Finset E) (S : Finset ι) := ∀ e, occurrences B S e ≤ 2

theorem Thin.subset (h : Thin B I) (s : J ⊆ I) : Thin B J :=
  fun e => le_trans (card_le_card (filter_subset_filter _ s)) (h e)

variable [Fintype E]

def binarySum (B : ι → Finset E) (S : Finset ι) :=
  univ.filter fun e => occurrences B S e % 2 = 1

theorem mem_binarySum {e : E} :
    e ∈ binarySum B S ↔ occurrences B S e % 2 = 1 := by simp [binarySum]

theorem binarySum_empty (B : ι → Finset E) : binarySum B ∅ = ∅ := by
  ext; simp [mem_binarySum,occurrences]

theorem binarySum_one (B : ι → Finset E) (i : ι) : binarySum B {i} = B i := by
  ext e
  rw [mem_binarySum,occurrences,card_filter,sum_singleton]
  by_cases a : e ∈ B i <;> simp [a]

variable [DecidableEq ι]

theorem binarySum_diff (B : ι → Finset E) (I J : Finset ι) :
    binarySum B (I ∆ J) = binarySum B I ∆ binarySum B J := by
  ext e
  rw [mem_symmDiff,mem_binarySum,mem_binarySum,mem_binarySum]
  unfold occurrences
  let p := fun i => e ∈ B i
  have h : (I ∆ J).filter p = (I.filter p \ J.filter p) ∪ (J.filter p \ I.filter p) := by
    ext i
    simp only [mem_symmDiff,mem_filter,mem_sdiff,mem_union]
    tauto
  have m : Disjoint (I.filter p \ J.filter p) (J.filter p \ I.filter p) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  rw [h,card_union_of_disjoint m,card_sdiff,card_sdiff,inter_comm (J.filter p)]
  have l := card_le_card (show I.filter p ∩ J.filter p ⊆ I.filter p from inter_subset_left)
  have r := card_le_card (show I.filter p ∩ J.filter p ⊆ J.filter p from inter_subset_right)
  unfold p at *
  omega

theorem binarySum_insert {i : ι} (a : i ∉ S) :
    binarySum B (insert i S) = B i ∆ binarySum B S := by
  have k : insert i S = ({i} : Finset ι) ∆ S := by
    ext v
    simp only [mem_insert,mem_symmDiff,mem_singleton]
    grind
  rw [k,binarySum_diff,binarySum_one]

def GeneratedBy (B : ι → Finset E) (I : Finset ι) (C : Finset E) :=
  ∃ S ⊆ I, binarySum B S = C

theorem GeneratedBy.closed : BinaryFamily.Closed (GeneratedBy B I) := by
  rintro C D ⟨S,a,rfl⟩ ⟨T,b,rfl⟩
  refine ⟨S ∆ T,?_,binarySum_diff B S T⟩
  exact fun _ h => (mem_symmDiff.mp h).elim (fun j => a j.1) (fun j => b j.1)

namespace UGraph
variable [DecidableEq V] {G : UGraph V E}

def BinaryBasis (G : UGraph V E) (B : ι → Finset E) (I : Finset ι) :=
  (∀ i ∈ I, Chain.CycleEdges G.step (B i)) ∧
    ∀ C, G.EvenOn C → ∃! S, S ⊆ I ∧ binarySum B S = C

theorem binary_even (h : ∀ i ∈ I, G.EvenOn (B i)) (s : S ⊆ I) : G.EvenOn (binarySum B S) := by
  induction S using Finset.induction_on with
  | empty => rw [binarySum_empty];intro v;simp [degreeOn]
  | @insert i S m ih =>
    rw [binarySum_insert m]
    exact G.evenOn_closed (h i (s (mem_insert_self _ _))) (ih ((subset_insert _ _).trans s))

theorem binaryBasis_of_total (c : ∀ i ∈ I, Chain.CycleEdges G.step (B i))
    (t : ∀ C, G.EvenOn C → GeneratedBy B I C)
    (a : ∀ S ⊆ I, binarySum B S = ∅ → S = ∅) : G.BinaryBasis B I := by
  refine ⟨c,fun C b => ?_⟩
  obtain ⟨S,l,u⟩ := t C b
  refine ⟨S,⟨l,u⟩,fun T h => ?_⟩
  have m : T ∆ S ⊆ I := fun _ k => (mem_symmDiff.mp k).elim
    (fun j => h.1 j.1) (fun j => l j.1)
  exact symmDiff_eq_bot.mp (a _ m (by rw [binarySum_diff,h.2,u,symmDiff_self];rfl))

end UGraph
end Xu
