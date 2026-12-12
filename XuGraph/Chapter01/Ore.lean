import XuGraph.Chapter01.Diameter
import XuGraph.Chapter01.Induced

namespace Xu
open Finset
variable {V E : Type*} [DecidableEq V] {k : ℕ}

private theorem representatives (l : V → ℕ) (surj : ∀ i ≤ k, ∃ x, l x = i) :
    ∃ (P : Finset V) (a b : V), #P = k+1 ∧ Set.InjOn l ↑P ∧ (∀ x ∈ P, l x ≤ k) ∧
      a ∈ P ∧ b ∈ P ∧ l a = 0 ∧ l b = k := by
  choose f hf using fun i : ℕ => surj (min i k) (min_le_right ..)
  have eq (i : ℕ) (h : i ≤ k) : l (f i) = i := (hf i).trans (min_eq_left h)
  have inj : Set.InjOn f ↑(range (k+1)) := by
    intro i hi j hj e
    rw [← eq i (Nat.le_of_lt_succ (mem_range.mp hi)),← eq j (Nat.le_of_lt_succ (mem_range.mp hj)),e]
  refine ⟨(range (k+1)).image f,f 0,f k,(card_image_of_injOn inj).trans (card_range _),?_,?_,
    mem_image_of_mem f (by simp),mem_image_of_mem f (by simp),eq 0 (by omega),eq k le_rfl⟩
  · intro x hx y hy e
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [eq i (Nat.le_of_lt_succ (mem_range.mp hi)),eq j (Nat.le_of_lt_succ (mem_range.mp hj))] at e
    exact congrArg f e
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (hf i).trans_le (min_le_right ..)

section
variable (H : SimpleGraph V) [DecidableRel H.Adj] (l : V → ℕ) (P : Finset V)
  (step : ∀ x y, H.Adj x y → l x ≤ l y + 1) (inj : Set.InjOn l ↑P)
include step inj

omit [DecidableEq V] in
private theorem atMostThree (x : V) : ∑ y ∈ P, entry H x y ≤ 3 := by
  unfold entry
  rw [← card_filter,← card_image_of_injOn (inj.mono (show ↑(P.filter (H.Adj x)) ⊆ (P : Set V)
    from filter_subset _ _))]
  refine (card_le_card (t := Icc (l x - 1) (l x + 1)) ?_).trans (by rw [Nat.card_Icc];omega)
  intro j hj
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  have a := (mem_filter.mp hy).2
  have := step _ _ a
  exact mem_Icc.mpr ⟨by omega,step _ _ a.symm⟩

private theorem alongLevels (bound : ∀ x ∈ P, l x ≤ k)
    (a b : V) (ha : a ∈ P) (hb : b ∈ P) (ea : l a = 0) (eb : l b = k) (c : #P = k+1) :
    ∑ x ∈ P, ∑ y ∈ P, entry H x y ≤ 2*k := by
  have single (x : V) (hx : x ∈ P) : ∑ y ∈ P, entry H x y ≤
      (if x ≠ a then 1 else 0) + (if x ≠ b then 1 else 0) := by
    unfold entry
    rw [← card_filter,← card_image_of_injOn (inj.mono (show ↑(P.filter (H.Adj x)) ⊆ (P : Set V)
      from filter_subset _ _))]
    let S := Icc (l x - 1) (min k (l x + 1))
    have top := bound x hx
    have sub : (P.filter (H.Adj x)).image l ⊆ S.erase (l x) := by
      intro j hj
      obtain ⟨y,h,rfl⟩ := mem_image.mp hj
      obtain ⟨hy,adj⟩ := mem_filter.mp h
      have := step _ _ adj
      exact mem_erase.mpr ⟨fun eq => adj.ne (inj hx hy eq.symm),
        mem_Icc.mpr ⟨by omega,le_min (bound y hy) (step _ _ adj.symm)⟩⟩
    refine (card_le_card sub).trans ?_
    have hS : l x ∈ S := mem_Icc.mpr ⟨by omega,by omega⟩
    rw [card_erase_of_mem hS,Nat.card_Icc]
    split_ifs <;> simp only [ne_eq, not_not] at * <;> subst_vars <;> omega
  refine (sum_le_sum single).trans ?_
  rw [sum_add_distrib,← card_filter,← card_filter,filter_ne',filter_ne',card_erase_of_mem ha,
    card_erase_of_mem hb,c]
  omega
end

private theorem within_unordered (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V) :
    ∑ x ∈ T, ∑ y ∈ T, entry H x y ≤ #T*(#T-1) := by
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  unfold entry
  rw [← card_filter,← card_erase_of_mem hx]
  exact card_le_card (fun y h => mem_erase.mpr ⟨(mem_filter.mp h).2.ne.symm,(mem_filter.mp h).1⟩)

theorem UGraph.ore_bound [Fintype V] [Fintype E] (G : UGraph V E) (s : G.Simple) (hd : G.diameter = k) :
    G.size ≤ k + (G.order-k+4)*(G.order-k-1)/2 := by
  classical
  let H := G.toSimpleGraph s
  obtain ⟨l,step,surj⟩ := G.labels hd
  obtain ⟨P,a,b,c,inj,bound,ha,hb,ea,eb⟩ := representatives l surj
  let T := Pᶜ
  let count (S U : Finset V) := ∑ x ∈ S, ∑ y ∈ U, entry H x y
  have inside : count P P ≤ 2*k := alongLevels H l P step inj bound a b ha hb ea eb c
  have outside : count T T ≤ #T*(#T-1) := within_unordered H T
  have cross : count T P ≤ #T*3 := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul T _ _ (fun x _ => atMostThree H l P step inj x)
  have flip : count P T = count T P := by
    unfold count
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      simp only [entry,H.adj_comm (u := y) (v := x)]
  have total : 2 * G.size = count P P + count T P + (count P T + count T T) := by
    rw [← G.handshaking]
    unfold count T
    rw [sum_add_sum_compl,sum_add_sum_compl,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    rw [sum_add_sum_compl,G.simple_degree s,← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter,card_filter]
    rfl
  have ct : #T + k + 1 = G.order := by
    have := card_le_univ P
    unfold T order
    rw [card_compl]
    omega
  rw [flip] at total
  have calcT : #T*(#T-1)+#T*6 = (#T+5)*#T := by
    cases #T <;> simp
    ring
  rw [show G.order-k+4 = #T+5 by omega,show G.order-k-1 = #T by omega,← calcT]
  omega

end Xu
