import XuGraph.Chapter04.ShortRoutes

namespace Xu
open Finset
open scoped Classical
variable {V E : Type*}

theorem greedy_pairs (r : V → V → Prop) (A B : Finset V) (h : A.card ≤ B.card) :
    ∃ f : V → V, (∀ a ∈ A, f a ∈ B) ∧ Set.InjOn f A ∧
      ∀ a ∈ A, ∀ b ∈ A, ¬ r a (f a) → ¬ r b (f b) → ¬ r a (f b) := by
  induction A using Finset.strongInductionOn generalizing B with
  | _ A ih =>
    by_cases good : ∃ a ∈ A, ∃ b ∈ B, r a b
    · obtain ⟨a,i,b,j,u⟩ := good
      obtain ⟨f,m,t,g⟩ := ih _ (erase_ssubset i) (B.erase b) (by
        rw [card_erase_of_mem i,card_erase_of_mem j];omega)
      let F (x : V) := if x = a then b else f x
      have selected : F a = b := if_pos rfl
      have rest (x) (y : x ≠ a) : F x = f x := if_neg y
      have ne (x) (p : x ∈ A) (w : x ≠ a) : f x ≠ b :=
        (mem_erase.mp (m x (mem_erase.mpr ⟨w,p⟩))).1
      refine ⟨F,?_,?_,?_⟩
      · intro x p
        rcases eq_or_ne x a with rfl|v
        · exact selected.symm ▸ j
        rw [rest x v]
        exact (mem_erase.mp (m x (mem_erase.mpr ⟨v,p⟩))).2
      · intro x p y q e
        by_cases v : x = a
        · subst x
          by_contra w
          exact ne y q (Ne.symm w) ((rest y (Ne.symm w)).symm.trans (e.symm.trans selected))
        by_cases w : y = a
        · subst y;exact (ne x p v ((rest x v).symm.trans (e.trans selected))).elim
        exact t (mem_erase.mpr ⟨v,p⟩) (mem_erase.mpr ⟨w,q⟩)
          ((rest x v).symm.trans (e.trans (rest y w)))
      intro x p y q k l
      have v : x ≠ a := by rintro rfl;exact k (selected.symm ▸ u)
      have w : y ≠ a := by rintro rfl;exact l (selected.symm ▸ u)
      rw [rest x v] at k
      rw [rest y w] at l ⊢
      exact g x (mem_erase.mpr ⟨v,p⟩) y (mem_erase.mpr ⟨w,q⟩) k l
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ↥A) (β := ↥B) (by simpa using h)
    let F (x : V) := if i : x ∈ A then (f ⟨x,i⟩).val else x
    have e (x) (p : x ∈ A) : F x = (f ⟨x,p⟩).val := dif_pos p
    have m (x) (p : x ∈ A) : F x ∈ B := by rw [e _ p]; exact Subtype.property _
    refine ⟨F,m,?_,fun a i b j _ _ t => good ⟨a,i,_,m b j,t⟩⟩
    intro x p y q w
    rw [e _ p,e _ q] at w
    exact congrArg Subtype.val (f.injective (Subtype.ext w))

namespace UGraph
variable (G : UGraph V E) {x y : V}

def Remote (x y a : V) := G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a

structure Pairing (x y : V) where
  far : V → V
  target : ∀ a, G.Adj x a → G.Adj y (far a)
  direct : ∀ a, G.Adj x a → (far a = x ↔ a = y)
  shared : ∀ a, G.Adj x a → G.Adj y a → far a = a
  remote : ∀ a, G.Remote x y a → G.Remote y x (far a)
  unique : ∀ a b, G.Adj x a → G.Adj x b → far a = far b → a = b
  maximal : ∀ a b, G.Remote x y a → G.Remote x y b → ¬ G.Adj a (far a) →
    ¬ G.Adj b (far b) → ¬ G.Adj a (far b)

theorem avoid_self (s : G.Simple) {u v} (m : G.Adj u v) : u ≠ v :=
  (G.toSimpleGraph s).ne_of_adj m

variable [Fintype V] [Fintype E] [DecidableEq V]

noncomputable def nbr (x : V) := univ.filter (G.Adj x)

omit [Fintype E] [DecidableEq V] in
theorem nbr_mem (x a : V) : a ∈ G.nbr x ↔ G.Adj x a := by simp [nbr]

theorem nbr_size (s : G.Simple) (x : V) : (G.nbr x).card = G.degree x := by
  rw [G.simple_degree s,← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext a
  rw [G.nbr_mem,SimpleGraph.mem_neighborFinset]
  rfl

theorem pair_exists (s : G.Simple) (b : G.degree x ≤ G.degree y) :
    Nonempty (G.Pairing x y) := by
  let A := (G.nbr x).erase y
  let B := (G.nbr y).erase x
  have l : A.card ≤ B.card := by
    simp only [A,B,card_erase_eq_ite,G.nbr_size s,G.nbr_mem]
    rw [show G.Adj y x ↔ G.Adj x y from ⟨G.adj_symm,G.adj_symm⟩]
    split <;> omega
  have c : (A \ B).card ≤ (B \ A).card := by
    have i := card_sdiff_add_card_inter A B
    have j := card_sdiff_add_card_inter B A
    rw [inter_comm B] at j
    omega
  obtain ⟨f,m,t,z⟩ := greedy_pairs G.Adj (A \ B) (B \ A) c
  have aux (x y a : V) :
      a ∈ ((G.nbr x).erase y \ (G.nbr y).erase x) ↔ G.Remote x y a := by
    simp only [mem_sdiff,mem_erase,G.nbr_mem,Remote]
    exact ⟨fun h => ⟨h.1.2,h.1.1,fun v => h.2 ⟨(G.avoid_self s h.1.2).symm,v⟩⟩,
      fun h => ⟨⟨h.2.1,h.1⟩,fun v => h.2.2 v.2⟩⟩
  let F (a : V) := if a = y then x else if G.Adj y a then a else f a
  have u (a) (i : G.Remote x y a) : F a = f a := by simp [F,i.2.1,i.2.2]
  have r (a) (i : G.Remote x y a) : G.Remote y x (F a) := by
    rw [u a i]
    exact (aux y x _).mp (m _ ((aux x y _).mpr i))
  have same (a) (_ : G.Adj x a) (j : G.Adj y a) : F a = a :=
    by simp [F,(G.avoid_self s j).symm,j]
  have first (a) (i : G.Adj x a) : F a = x ↔ a = y := by
    by_cases q : a = y
    · simp [F,q]
    by_cases j : G.Adj y a
    · rw [same _ i j]
      simp [q,(G.avoid_self s i).symm]
    simp [q,(r a ⟨i,q,j⟩).2.1]
  refine ⟨F,?_,first,same,r,?_,?_⟩
  · intro a i
    by_cases q : a = y
    · rw [(first a i).mpr q]
      exact G.adj_symm (q ▸ i)
    by_cases j : G.Adj y a
    · rwa [same _ i j]
    exact (r a ⟨i,q,j⟩).1
  · intro a b i j w
    by_cases ca : a = y
    · exact ca.trans ((first b j).mp (w.symm.trans ((first a i).mpr ca))).symm
    by_cases cb : b = y
    · exact ((first a i).mp (w.trans ((first b j).mpr cb))).trans cb.symm
    by_cases ga : G.Adj y a
    · rw [same _ i ga] at w
      by_cases gb : G.Adj y b
      · exact w.trans (same _ j gb)
      exact ((r b ⟨j,cb,gb⟩).2.2 (w ▸ i)).elim
    by_cases gb : G.Adj y b
    · rw [same _ j gb] at w
      exact ((r a ⟨i,ca,ga⟩).2.2 (w.symm ▸ j)).elim
    have p : G.Remote x y a := ⟨i,ca,ga⟩
    have q : G.Remote x y b := ⟨j,cb,gb⟩
    rw [u a p,u b q] at w
    exact t ((aux x y _).mpr p) ((aux x y _).mpr q) w
  intro a b p q
  rw [u a p,u b q]
  exact z _ ((aux x y _).mpr p) _ ((aux x y _).mpr q)

end UGraph
end Xu
