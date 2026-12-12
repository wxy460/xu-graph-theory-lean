import XuGraph.Chapter01.CycleDistance
import XuGraph.Chapter01.MultipleCycle

namespace Xu
open Finset
variable {V E : Type*} [Fintype V] {k : ℕ}

theorem DGraph.labels (D : DGraph V E) (hd : D.diameter = k) :
    ∃ l : V → ℕ, (∀ x y, D.Arc x y → l x ≤ l y + 1) ∧ (∀ x, l x ≤ k) ∧
      (∀ i ≤ k, ∃ x, l x = i) := by
  obtain ⟨u,y,h⟩ := Chain.diametral (fun e a b => D.ends e = (a,b)) D.vertices
  let l (x : V) := (D.distance x y).toNat
  have hl (x : V) : (l x : ℕ∞) = D.distance x y :=
    ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top k) (Chain.diameter_le.mp hd.le x y))
  refine ⟨l,?_,?_,?_⟩
  · intro a b adj
    rw [← ENat.coe_le_coe,Nat.cast_add,Nat.cast_one,hl,hl,add_comm]
    exact (Chain.triangle _ a b y).trans (add_le_add_left (D.arc_le adj) _)
  · intro x
    exact ENat.coe_le_coe.mp ((hl x).trans_le (Chain.diameter_le.mp hd.le x y))
  · intro i hi
    obtain ⟨x,hx⟩ := Chain.realize_level (h.trans hd) i hi
    exact ⟨x,Nat.cast_injective ((hl x).trans hx)⟩

private theorem forbidden_pairs [DecidableEq V] (l : V → ℕ) (bound : ∀ x, l x ≤ k)
    (surj : ∀ i ≤ k, ∃ x, l x = i) :
    k+1 ≤ Fintype.card V ∧
    k*(k-1)+2*((Fintype.card V-(k+1))*(k-2)) ≤
    2 * #{p : V × V | l p.2 + 1 < l p.1} := by
  choose f hf using fun i : ℕ => surj (min i k) (min_le_right ..)
  have eq (i : ℕ) (hi : i ≤ k) : l (f i) = i := (hf i).trans (min_eq_left hi)
  have inj : Set.InjOn f ↑(range (k+1)) := by
    intro i hi j hj h
    exact (eq i (Nat.le_of_lt_succ (mem_range.mp hi))).symm.trans
      ((congrArg l h).trans (eq j (Nat.le_of_lt_succ (mem_range.mp hj))))
  let P := (range (k+1)).image f
  have c : #P = k+1 := (card_image_of_injOn inj).trans (card_range _)
  refine ⟨c ▸ card_le_univ P,?_⟩
  let w (x y : V) := if l y + 1 < l x then 1 else (0 : ℕ)
  have row (x : V) : l x - 1 ≤ ∑ y ∈ P, w x y := by
    have h := bound x
    unfold P w
    rw [sum_image inj,← card_filter]
    refine (card_range (l x-1)).symm.le.trans (card_le_card ?_)
    intro j hj
    have hj' := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [eq j (by omega)];omega⟩
  have col (y : V) : k-l y-1 ≤ ∑ x ∈ P, w x y := by
    unfold P w
    rw [sum_image inj,← card_filter]
    have h : Ico (l y+2) (k+1) ⊆ (range (k+1)).filter (fun i => l y + 1 < l (f i)) := by
      intro j hj
      obtain ⟨a,b⟩ := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr b,by rw [eq j (by omega)];omega⟩
    exact le_trans (by rw [Nat.card_Ico];omega) (card_le_card h)
  have inner : k*(k-1) ≤ 2 * ∑ x ∈ P, ∑ y ∈ P, w x y := by
    have hl := sum_le_sum (s := P) fun x _ => row x
    have total : ∑ x ∈ P, (l x - 1) = ∑ i ∈ range k, i := by
      unfold P
      rw [sum_image inj]
      have e : ∑ i ∈ range (k+1), (l (f i)-1) = ∑ i ∈ range (k+1), (i-1) :=
        sum_congr rfl fun i hi => by rw [eq i (by have := mem_range.mp hi;omega)]
      rw [e,sum_range_succ']
      simp
    rw [total] at hl
    have := sum_range_id_mul_two k
    omega
  have cross : #(Pᶜ) * (k-2) ≤
      (∑ x ∈ Pᶜ, ∑ y ∈ P, w x y) + (∑ x ∈ P, ∑ y ∈ Pᶜ, w x y) := by
    rw [sum_comm (s := P),← sum_add_distrib,← smul_eq_mul]
    apply card_nsmul_le_sum
    intro x _
    exact le_trans (by omega) (add_le_add (row x) (col x))
  rw [card_compl,c] at cross
  have split (x : V) : (∑ y, w x y) = (∑ y ∈ P, w x y) + (∑ y ∈ Pᶜ, w x y) :=
    (sum_add_sum_compl P _).symm
  rw [card_filter,Fintype.sum_prod_type]
  change _ ≤ 2 * ∑ x, ∑ y, w x y
  simp_rw [split]
  rw [sum_add_distrib,← sum_add_sum_compl P (fun x => ∑ y ∈ P, w x y),
    ← sum_add_sum_compl P (fun x => ∑ y ∈ Pᶜ, w x y)]
  omega

theorem DGraph.diameter_size [Fintype E] [DecidableEq V] (D : DGraph V E)
    (s : D.Simple) (hd : D.diameter = k) :
    2*D.size+k+4 ≤ 2*D.order*(D.order+1-k)+k^2 := by
  obtain ⟨l,step,bound,surj⟩ := D.labels hd
  obtain ⟨hk,lo⟩ := forbidden_pairs l bound surj
  let S := (univ : Finset (V × V)).filter (fun p => l p.2 + 1 < l p.1)
  have dis : Disjoint (univ.image D.ends) S := by
    apply disjoint_left.mpr
    intro p hp hs
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    exact (not_lt.mpr (step _ _ ⟨e,rfl⟩)) (mem_filter.mp hs).2
  have sub : univ.image D.ends ∪ S ⊆ (univ : Finset V).offDiag := by
    intro p hp
    refine mem_offDiag.mpr ⟨mem_univ _,mem_univ _,?_⟩
    rcases mem_union.mp hp with a | b
    · obtain ⟨e,_,rfl⟩ := mem_image.mp a
      exact s.1 e
    · have := (mem_filter.mp b).2
      intro e
      rw [e] at this
      omega
  have up := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ s.2,offDiag_card,card_univ,card_univ] at up
  let m := Fintype.card V - (k+1)
  have ord : Fintype.card V = m+k+1 := by dsimp [m];omega
  have a : k*(k-1)+k = k^2 := by cases k <;> simp; ring
  have b := Nat.mul_le_mul_left m (show k ≤ k-2+2 by omega)
  change k*(k-1)+2*(m*(k-2)) ≤ 2 * #S at lo
  rw [show Fintype.card V * Fintype.card V - Fintype.card V =
      Fintype.card V * (Fintype.card V - 1) by rw [Nat.mul_sub,Nat.mul_one],
    ord,show m+k+1-(1 : ℕ) = m+k by omega] at up
  unfold size order
  rw [ord,show m+k+1+1-k = m+2 by omega]
  nlinarith

theorem doubledCycle_diameter :
    doubledCycle.Strong ∧ doubledCycle.diameter = 2 ∧
    2*doubledCycle.size+2+4 > 2*doubledCycle.order*(doubledCycle.order+1-2)+2^2 := by
  have eq : doubledCycle.diameter = (DGraph.cycleGraph 2).diameter := by
    apply le_antisymm
    · apply Chain.map_diameter (id : Fin 3 → Fin 3) Function.surjective_id
      intro e x y he
      exact doubledCycle.arc_le ⟨(e,false),he⟩
    · apply Chain.map_diameter (id : Fin 3 → Fin 3) Function.surjective_id
      intro e x y he
      exact (DGraph.cycleGraph 2).arc_le ⟨e.1,he⟩
  rw [DGraph.cycle_diameter] at eq
  exact ⟨doubledCycle.diameter_finite.mp (by rw [eq];exact ENat.coe_ne_top _),by simpa using eq,
    by decide⟩

end Xu
