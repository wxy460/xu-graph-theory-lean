import XuGraph.Chapter03.DualMinors

namespace Xu.UGraph
open Finset
variable {V E ι : Type*} {G : UGraph V E} [DecidableEq E] [Fintype E]
    {I : Finset ι} {B : ι → Finset E} {T : Finset E} {A : E → Finset E}

theorem FundamentalSystem.coordinates (a : G.FundamentalSystem T A) {S : Finset E}
    (s : S ⊆ Tᶜ) {i : E} (m : i ∉ T) : i ∈ binarySum A S ↔ i ∈ S := by
  have f : S.filter (fun j => i ∈ A j) = S.filter (fun j => i = j) := by
    apply filter_congr
    intro j l
    exact a.trace m (mem_compl.mp (s l))
  rw [mem_binarySum,occurrences,f,card_filter,sum_ite_eq]
  by_cases w : i ∈ S <;> simp [w]

variable [DecidableEq V] [DecidableEq ι]

theorem FundamentalSystem.basis [Finite V] (a : G.FundamentalSystem T A) :
    G.BinaryBasis A Tᶜ := by
  have cycles : ∀ i ∈ Tᶜ, Chain.CycleEdges G.step (A i) :=
    fun i h => (a.2 i (mem_compl.mp h)).1
  refine binaryBasis_of_total cycles ?_ ?_
  · intro C even
    refine ⟨C ∩ Tᶜ,inter_subset_right,?_⟩
    apply G.unique_even_on a.1.1
      (binary_even (B := A) (I := Tᶜ) (fun i h => (G.cycle_degree (cycles i h)).1)
        inter_subset_right) even
    intro i m
    rw [a.coordinates inter_subset_right m,mem_inter,mem_compl,and_iff_left m]
  intro S l t
  apply eq_empty_of_forall_notMem
  intro i m
  have w := (a.coordinates l (mem_compl.mp (l m))).mpr m
  rw [t] at w
  exact notMem_empty i w

theorem BinaryBasis.enumerate (h : G.BinaryBasis B I)
    [DecidablePred G.EvenOn] : (univ.filter G.EvenOn).card = 2 ^ I.card := by
  rw [← card_powerset]
  apply Eq.symm
  apply card_bij (fun S _ => binarySum B S)
  · intro S s
    exact mem_filter.mpr ⟨mem_univ _,
      binary_even (B := B) (fun i l => (G.cycle_degree (h.1 i l)).1) (mem_powerset.mp s)⟩
  · intro S s U u w
    have m := binary_even (B := B) (fun i l => (G.cycle_degree (h.1 i l)).1) (mem_powerset.mp s)
    exact (h.2 _ m).unique ⟨mem_powerset.mp s,rfl⟩ ⟨mem_powerset.mp u,w.symm⟩
  intro C c
  obtain ⟨S,⟨s,b⟩,_⟩ := h.2 C (mem_filter.mp c).2
  exact ⟨_,mem_powerset.mpr s,b⟩

theorem BinaryBasis.size [Fintype V] (h : G.BinaryBasis B I) :
    I.card + G.order = G.size + G.components := by
  classical
  obtain ⟨U,D,b⟩ := G.fundamental_system_exists
  have eq := h.enumerate.symm.trans b.basis.enumerate
  have k : I.card = Uᶜ.card :=
    le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp eq.le)
      ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp eq.ge)
  have u := G.spanning_size b.1
  have v : U.card + Uᶜ.card = G.size := card_add_card_compl _
  omega

theorem BinaryBasis.count_bound (h : G.BinaryBasis B I) (t : Thin B I)
    {g : ℕ} (b : ∀ C, Chain.CycleEdges G.step C → g ≤ C.card) (a : I.Nonempty) :
    (I.card + 1) * g ≤ G.size * 2 := by
  have u : (binarySum B I).Nonempty := by
    by_contra! k
    have e : G.EvenOn ∅ := fun _ => by simp [degreeOn]
    have w := (h.2 _ e).unique (y₁ := I) (y₂ := ∅) ⟨Finset.Subset.refl _,k⟩
      ⟨empty_subset _,binarySum_empty B⟩
    exact a.ne_empty w
  obtain ⟨e,m⟩ := u
  obtain ⟨C,c,_,z⟩ := G.cycle_in_even
    (binary_even (B := B) (I := I) (fun i l => (G.cycle_degree (h.1 i l)).1)
      (Finset.Subset.refl _)) m
  have lo : g ≤ (binarySum B I).card := (b _ z).trans (card_le_card c)
  have v : ∑ _ ∈ I, g ≤ ∑ i ∈ I, (B i).card := sum_le_sum fun i l => b _ (h.1 i l)
  have w : ∑ d, occurrences B I d = ∑ i ∈ I, (B i).card := by
    simp only [occurrences,card_filter]
    rw [sum_comm]
    simp
  have k : ∑ d, (occurrences B I d + (if occurrences B I d % 2 = 1 then 1 else 0)) ≤
      ∑ _ : E, (2 : ℕ) := by
    apply sum_le_sum
    intro d _
    have q := t d
    split <;> omega
  rw [sum_const,smul_eq_mul] at v
  rw [sum_add_distrib,w,← card_filter,sum_const,smul_eq_mul] at k
  change (∑ i ∈ I, (B i).card) + (binarySum B I).card ≤ G.size * 2 at k
  rw [add_mul,one_mul]
  exact (Nat.add_le_add v lo).trans k

end Xu.UGraph
