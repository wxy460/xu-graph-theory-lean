import XuGraph.Chapter03.FlipSystem

namespace Xu.FlagCount
open Finset Equiv
variable {A : Type*} (a b : Perm A) (ha : ∀ x, a (a x) = x) (hb : ∀ x, b (b x) = x)
    (da : ∀ x, a x ≠ x) (db : ∀ x, b x ≠ x)
include ha hb da db

theorem separate (i : ℕ) (y : A) : ((a*b)^i) y ≠ a y := by
  induction i using Nat.strong_induction_on generalizing y with
  | h i ih =>
    match i with
    | 0 => simpa using (da y).symm
    | 1 =>
      rw [pow_one,Perm.mul_apply]
      exact fun h => db y (a.injective h)
    | i+2 =>
      rw [pow_succ',pow_succ,Perm.mul_apply]
      intro e
      have m := a.injective e
      exact ih i (by omega) ((a*b) y) (by
        simpa only [Perm.mul_apply,hb,ha] using congrArg b m)

variable [Fintype A]

theorem period (F : Finset A) (h : ℕ) (card : F.card = 2*h) (u : ∀ y ∈ F, a y ∈ F)
    (v : ∀ y ∈ F, b y ∈ F) (x : A) (m : x ∈ F)
    (conn : ∀ P : A → Prop, P x → (∀ y, P y → P (a y)) → (∀ y, P y → P (b y)) →
      ∀ y ∈ F, P y) : ((a*b)^h) x = x := by
  classical
  let p := a*b
  let C := univ.filter (p.SameCycle x)
  have mem (z) : z ∈ C ↔ p.SameCycle x z := by simp [C]
  have start := (mem x).mpr (Perm.SameCycle.refl p x)
  have cy : p.IsCycleOn (↑C : Set A) := by
    refine ⟨⟨fun y l => (mem _).mpr ((mem y).mp l).apply_right,p.injective.injOn,?_⟩,
      fun y l z k => ((mem y).mp l).symm.trans ((mem z).mp k)⟩
    exact fun y t => ⟨p.symm y,(mem _).mpr (Perm.sameCycle_symm_apply_right.mpr
      ((mem _).mp t)),p.apply_symm_apply y⟩
  have sub : C ⊆ F := by
    intro z k
    obtain ⟨i,lt,rfl⟩ := ((mem z).mp k).exists_pow_eq'
    clear k lt
    induction i with
    | zero => exact m
    | succ i ih =>
      rw [pow_succ',Perm.mul_apply]
      exact u _ (v _ ih)
  let D := C.map a.toEmbedding
  have md (z) : z ∈ D ↔ a z ∈ C := by
    constructor
    · intro t
      obtain ⟨w,l,rfl⟩ := mem_map.mp t
      simpa only [Equiv.toEmbedding_apply,ha] using l
    · intro t
      exact mem_map.mpr ⟨a z,t,ha z⟩
  have d : Disjoint C D := by
    apply disjoint_left.mpr
    intro z k l
    obtain ⟨i,_,t⟩ := (((mem z).mp k).symm.trans ((mem _).mp ((md z).mp l))).exists_pow_eq'
    exact separate a b ha hb da db i z t
  have s : F = C ∪ D := by
    apply Subset.antisymm
    · apply conn (· ∈ C ∪ D) (mem_union_left _ start)
      · intro y l
        rcases mem_union.mp l with k|k
        · exact mem_union_right _ ((md _).mpr (by rwa [ha]))
        exact mem_union_left _ ((md _).mp k)
      intro y l
      rcases mem_union.mp l with k|k
      · exact mem_union_right _ ((md _).mpr ((mem _).mpr ((mem y).mp k).apply_right))
      apply mem_union_left
      apply (mem _).mpr
      rw [← Perm.sameCycle_apply_right]
      simpa only [p,Perm.mul_apply,hb] using (mem _).mp ((md _).mp k)
    intro y hy
    rcases mem_union.mp hy with k|k
    · exact sub k
    simpa only [ha] using u _ (sub ((md y).mp k))
  rw [s,card_union_of_disjoint d,show D.card = C.card from card_map _] at card
  rw [show h = C.card by omega]
  exact cy.pow_card_apply start

end Xu.FlagCount
