import XuGraph.Chapter01.Connectivity
import XuGraph.Chapter01.Counting
import Mathlib.Tactic.Linarith

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {S : Set V}

theorem no_out (h : ¬D.Strong) :
    ∃ S : Set V, S.Nonempty ∧ Sᶜ.Nonempty ∧ ¬(D.outCut S).Nonempty := by
  rw [D.strong_iff_cut] at h
  push Not at h
  obtain ⟨S,hs,ht,eq⟩ := h
  exact ⟨S,hs,ht,by simp [eq]⟩

theorem no_out_arc (empty : ¬(D.outCut S).Nonempty) {x y : V} (hx : x ∈ S) (hy : y ∉ S) :
    ¬ D.Arc x y := by
  rintro ⟨e,r⟩
  exact empty ⟨e,by simpa [tail,r] using hx,by simpa [head,r] using hy⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem no_out_bound (h : D.Simple) (empty : ¬(D.outCut S).Nonempty) {x : V} (hx : x ∈ S) :
    D.outDegree x + 1 ≤ S.ncard := by
  classical
  let A := univ.filter (fun e => D.tail e = x)
  have inj : Set.InjOn D.head ↑A := fun a ha b hb eq =>
    h.2 (Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) eq)
  have notin : x ∉ A.image D.head := by
    intro hx'
    obtain ⟨e,he,r⟩ := mem_image.mp hx'
    exact h.1 e ((mem_filter.mp he).2.trans r.symm)
  have sub : ↑(insert x (A.image D.head)) ⊆ S := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact by_contra fun bad => empty ⟨e, (mem_filter.mp he).2.symm ▸ hx,bad⟩
  have le := Set.ncard_le_ncard sub
  rw [Set.ncard_coe_finset, card_insert_of_notMem notin, card_image_of_injOn inj] at le
  simpa [outDegree,A] using le

theorem no_in_bound (h : D.Simple) (empty : ¬(D.outCut S).Nonempty) {y : V} (hy : y ∉ S) :
    D.inDegree y + 1 ≤ Sᶜ.ncard := by
  have hs : D.reverse.Simple := ⟨fun e eq => h.1 e (Eq.symm eq),
    fun _ _ eq => h.2 (Prod.swap_injective eq)⟩
  apply D.reverse.no_out_bound hs _ hy
  rintro ⟨e,ht,hh⟩
  exact empty ⟨e,not_not.mp hh,ht⟩

omit [DecidableEq V] in
theorem missing_rectangle (h : D.Simple) (empty : ¬(D.outCut S).Nonempty) :
    D.size + S.ncard * Sᶜ.ncard ≤ D.order * (D.order - 1) := by
  classical
  let old := univ.image D.ends
  let absent := S.toFinset ×ˢ Sᶜ.toFinset
  have dis : Disjoint old absent := by
    apply disjoint_left.mpr
    rintro p hp hn
    obtain ⟨e,_,rfl⟩ := mem_image.mp hp
    have a := mem_product.mp hn
    exact empty ⟨e,Set.mem_toFinset.mp a.1,Set.mem_toFinset.mp a.2⟩
  have sub : old ∪ absent ⊆ (univ : Finset V).offDiag := by
    intro p hp
    refine mem_offDiag.mpr ⟨mem_univ _,mem_univ _,?_⟩
    rcases mem_union.mp hp with hp|hp
    · obtain ⟨e,_,rfl⟩ := mem_image.mp hp
      exact h.1 e
    have a := mem_product.mp hp
    have hx : p.1 ∈ S := Set.mem_toFinset.mp a.1
    have hy : p.2 ∉ S := Set.mem_toFinset.mp a.2
    exact fun eq => hy (eq ▸ hx)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_image_of_injective _ h.2,card_product,
    ← Set.ncard_eq_toFinset_card',← Set.ncard_eq_toFinset_card',offDiag_card,card_univ,card_univ] at le
  simpa only [order,size,Nat.mul_sub,Nat.mul_one] using le

theorem strong_of_missing_degrees (h : D.Simple)
    (bound : ∀ x y, ¬D.Arc x y → D.order - 1 ≤ D.outDegree x + D.inDegree y) : D.Strong := by
  by_contra bad
  obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,empty⟩ := D.no_out bad
  have a := D.no_out_bound h empty hx
  have b := D.no_in_bound h empty hy
  have c := bound x y (D.no_out_arc empty hx hy)
  have eq : S.ncard + Sᶜ.ncard = D.order := by
    simpa only [order,Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
  omega

theorem strong_of_size (h : D.Simple) {k : ℕ} (deg : k ≤ D.minDegree)
    (bound : D.order * (D.order - 1) - (k+1)*(D.order-k-1) < D.size) : D.Strong := by
  by_contra bad
  obtain ⟨S,⟨x,hx⟩,⟨y,hy⟩,empty⟩ := D.no_out bad
  have a := D.no_out_bound h empty hx
  have b := D.no_in_bound h empty hy
  have eq : S.ncard + Sᶜ.ncard = D.order := by
    simpa only [order,Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl S
  have ox : k ≤ D.outDegree x := (le_min_iff.mp deg).1.trans (inf'_le _ (mem_univ _))
  have iy : k ≤ D.inDegree y := (le_min_iff.mp deg).2.trans (inf'_le _ (mem_univ _))
  have prod : (k+1) * (D.order-k-1) ≤ S.ncard * Sᶜ.ncard := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ S.ncard by omega)
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ Sᶜ.ncard by omega)
    rw [show D.order-k-1 = k+1+l+r by omega,hl,hr]
    nlinarith [Nat.zero_le (l*r)]
  have cut := D.missing_rectangle h empty
  omega

omit [DecidableEq V] in
theorem strong_of_dense (h : D.Simple) (bound : (D.order-1)^2 < D.size) : D.Strong := by
  classical
  apply D.strong_of_size h (Nat.zero_le D.minDegree)
  have ne := D.vertices
  have pos : 0 < D.order := Fintype.card_pos
  have eq : D.order * (D.order-1) = (D.order-1)^2 + (D.order-1) := by
    nth_rw 1 [show D.order = (D.order-1)+1 by omega]
    ring
  simp only [eq,Nat.sub_zero,zero_add,one_mul,Nat.add_sub_cancel_right]
  exact bound

end Xu.DGraph
