import XuGraph.Chapter01.Parts
import XuGraph.Chapter01.Ramsey

namespace Xu
open Finset SimpleGraph
variable {V : Type} {k : ℕ}

def outside (c : V → Fin k) (S : Finset V) (x : V) := S.filter (fun y => c x ≠ c y)

section
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def DominatesOn (S : Finset V) (c : V → Fin k) :=
  (∀ x ∈ S, #(adjacentIn G S x) ≤ #(outside c S x)) ∧
  ((∀ x ∈ S, #(adjacentIn G S x) = #(outside c S x)) →
    ∀ x ∈ S, adjacentIn G S x = outside c S x)

theorem extend_parts [DecidableEq V] {S A : Finset V} (sub : A ⊆ S)
    (mx : ∀ x ∈ S, #(adjacentIn G S x) ≤ #A)
    {c : V → Fin k} (ih : DominatesOn G A c) :
    ∃ d : V → Fin (k+1), DominatesOn G S d := by
  let B := S \ A
  let d (x : V) : Fin (k+1) := if x ∈ A then (c x).succ else 0
  have un : A ∪ B = S := union_sdiff_of_subset sub
  have dis : Disjoint A B := disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 a
  have split (x : V) : adjacentIn G S x = adjacentIn G A x ∪ adjacentIn G B x := by
    unfold adjacentIn
    rw [← filter_union,un]
  have deg (x : V) : #(adjacentIn G S x) =
      #(adjacentIn G A x) + #(adjacentIn G B x) := by
    rw [split]
    exact card_union_of_disjoint (disjoint_filter_filter dis)
  have inner (x : V) (hx : x ∈ A) : outside d S x = outside c A x ∪ B := by
    ext y
    by_cases hy : y ∈ A
    · simp [outside, d, hx, hy, sub hy, B]
    · simp [outside, d, hx, hy, B]
  have bound (x : V) (hx : x ∈ A) : #(outside d S x) = #(outside c A x) + #B := by
    rw [inner x hx]
    exact card_union_of_disjoint (dis.mono_left (filter_subset _ _))
  have outer (x : V) (hx : x ∉ A) : outside d S x = A := by
    ext y
    by_cases hy : y ∈ A
    · simp [outside, d, hx, hy, sub hy, Ne.symm (Fin.succ_ne_zero _)]
    · simp [outside, d, hx, hy]
  have lim (x : V) : #(adjacentIn G B x) ≤ #B := card_le_card (filter_subset _ _)
  refine ⟨d, ?_, ?_⟩
  · intro x hx
    by_cases ax : x ∈ A
    · rw [deg, bound _ ax]
      exact Nat.add_le_add (ih.1 x ax) (lim x)
    · rw [outer _ ax]
      exact mx x hx
  intro eq
  have both (x : V) (ax : x ∈ A) : #(adjacentIn G A x) = #(outside c A x) ∧
      adjacentIn G B x = B := by
    have e := eq x (sub ax)
    rw [deg, bound _ ax] at e
    have := ih.1 x ax
    have := lim x
    exact ⟨by omega,eq_of_subset_of_card_le (filter_subset _ _) (by omega)⟩
  have same := ih.2 (fun x hx => (both x hx).1)
  intro x hx
  by_cases ax : x ∈ A
  · rw [split,same _ ax,(both x ax).2,inner _ ax]
  · apply Eq.symm
    apply eq_of_subset_of_card_le _ (eq x hx).le
    rw [outer x ax]
    intro y hy
    have mem : x ∈ adjacentIn G B y := (both y hy).2.symm ▸ mem_sdiff.mpr ⟨hx,ax⟩
    exact mem_filter.mpr ⟨sub hy,(mem_filter.mp mem).2.symm⟩

theorem dominate_subset (S : Finset V) (hk : 0 < k) (h : G.CliqueFreeOn S (k+1)) :
    ∃ c : V → Fin k, DominatesOn G S c := by
  classical
  induction k, hk using Nat.le_induction generalizing S with
  | base =>
    have empty (x : V) (hx : x ∈ S) : adjacentIn G S x = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      obtain ⟨sy,a⟩ := mem_filter.mp hy
      exact (cliqueFreeOn_two G).mp h hx sy a.ne a
    refine ⟨fun _ => 0, fun x hx => ?_,fun _ x hx => ?_⟩ <;> simp [empty _ hx, outside]
  | succ k _ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ => 0, by simp [DominatesOn]⟩
    obtain ⟨v,hv,mx⟩ := S.exists_max_image (fun x => #(adjacentIn G S x)) hs
    have sub : ↑(adjacentIn G S v) ⊆ (S : Set V) ∩ G.neighborSet v :=
      fun _ hy => mem_filter.mp hy
    obtain ⟨c,hc⟩ := ih _ ((h.of_succ G hv).subset G sub)
    exact extend_parts G (filter_subset _ _) mx hc

end

variable [Fintype V]

theorem refine_parts (c : V → Fin k) (hn : k ≤ Fintype.card V) :
    ∃ d : V → Fin k, Function.Surjective d ∧ ∀ x y, c x ≠ c y → d x ≠ d y := by
  classical
  let choices := univ.filter (fun d : V → Fin k => ∀ x y, c x ≠ c y → d x ≠ d y)
  have mem (d : V → Fin k) : d ∈ choices ↔ ∀ x y, c x ≠ c y → d x ≠ d y := by simp [choices]
  obtain ⟨d,hd,full⟩ := choices.exists_max_image (fun d => #(univ.image d))
    ⟨c,(mem c).mpr (fun _ _ h => h)⟩
  have ref := (mem d).mp hd
  refine ⟨d,?_,ref⟩
  by_contra ns
  have ni : ¬Function.Injective d := by
    intro inj
    have sz := Fintype.card_le_of_injective d inj
    rw [Fintype.card_fin] at sz
    exact ns ((Fintype.bijective_iff_injective_and_card d).mpr
      ⟨inj, by rw [Fintype.card_fin]; omega⟩).2
  unfold Function.Injective at ni
  unfold Function.Surjective at ns
  push Not at ni ns
  obtain ⟨x,y,xy,ne⟩ := ni
  obtain ⟨i,missing⟩ := ns
  let e := Function.update d x i
  have valid : e ∈ choices := by
    rw [mem]
    intro u v a
    have sep := ref u v a
    by_cases l : u = x
    · subst u
      have r : v ≠ x := fun h => a (congrArg c h.symm)
      simp [e,r,Ne.symm (missing v)]
    by_cases r : v = x
    · subst v; simp [e,l,missing u]
    simp [e,l,r,sep]
  have sub : insert i (univ.image d) ⊆ univ.image e := by
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · exact mem_image.mpr ⟨x,mem_univ _,by simp [e]⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    by_cases eq : v = x
    · subst v
      exact mem_image.mpr ⟨y,mem_univ _,by simp [e, Ne.symm ne, xy]⟩
    exact mem_image.mpr ⟨v,mem_univ _,by simp [e,eq]⟩
  have impossible := (card_le_card sub).trans (full e valid)
  rw [card_insert_of_notMem (by simpa using missing)] at impossible
  omega

def byParts (d : V → Fin k) : SimpleGraph V where
  Adj x y := d x ≠ d y

instance (d : V → Fin k) : DecidableRel (byParts d).Adj :=
  fun x y => inferInstanceAs (Decidable (d x ≠ d y))

theorem erdos_domination (G : SimpleGraph V) [DecidableRel G.Adj] (hk : 0 < k)
    (hn : k ≤ Fintype.card V) (h : G.CliqueFree (k+1)) :
    ∃ d : V → Fin k, CompleteParts (byParts d) d ∧
      (∀ x, G.degree x ≤ (byParts d).degree x) ∧
      ((∀ x, G.degree x = (byParts d).degree x) ↔ Nonempty (G ≃g byParts d)) := by
  obtain ⟨c,le,eq⟩ := dominate_subset G univ hk (h.cliqueFreeOn G)
  obtain ⟨d,surj,ref⟩ := refine_parts c hn
  have sub (x : V) : outside c univ x ⊆ outside d univ x := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,ref x y (mem_filter.mp hy).2⟩
  have deg (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
      H.degree x = #(adjacentIn H univ x) := by
    rw [← card_neighborFinset_eq_degree,neighborFinset_eq_filter]
    rfl
  have bound (x : V) : G.degree x ≤ (byParts d).degree x := by
    rw [deg, deg]
    exact (le x (mem_univ _)).trans (card_le_card (sub x))
  refine ⟨d, ⟨surj, fun _ _ => Iff.rfl⟩, bound, ?_, ?_⟩
  · intro he
    have total (x : V) : #(adjacentIn G univ x) = #(outside d univ x) := by
      simpa only [deg] using he x
    have old (x : V) (_ : x ∈ univ) : #(adjacentIn G univ x) = #(outside c univ x) :=
      le_antisymm (le x (mem_univ _)) ((card_le_card (sub x)).trans_eq (total x).symm)
    have sets (x : V) : adjacentIn G univ x = outside d univ x :=
      (eq old x (mem_univ _)).trans (eq_of_subset_of_card_le (sub x)
        ((total x).symm.trans (old x (mem_univ _))).le)
    have same : G = byParts d := by
      ext x y
      have iff : y ∈ adjacentIn G univ x ↔ y ∈ outside d univ x := by rw [sets]
      simpa [adjacentIn,outside,byParts] using iff
    rw [same]
    exact ⟨Iso.refl⟩
  · rintro ⟨iso⟩ x
    apply (sum_eq_sum_iff_of_le (s := univ) (fun y _ => bound y)).mp _ x (mem_univ _)
    rw [sum_degrees_eq_twice_card_edges,sum_degrees_eq_twice_card_edges,iso.card_edgeFinset_eq]

end Xu
