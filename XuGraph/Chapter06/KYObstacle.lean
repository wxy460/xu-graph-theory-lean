import XuGraph.Chapter06.KYCompress

namespace Xu.KY
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {S R T A B : Finset V} {x y z : V}

variable {X W : Finset V} {f : V → V}

theorem Failure.lift (b : Failure G S) (s : A ⊆ S) (a : Collapse A R X f)
    (l : #X ≤ 3) (m : #X < #R)
    (n : ¬ Paint (compressed G A X f) (reduced A R X)) :
    ∃ W ⊆ reduced A R X, (W \ X).Nonempty ∧
      pot G (R ∪ (W \ X)) ≤ pot G R - 6 ∧
      (4 < pot G (R ∪ (W \ X)) → pot G R ≤ 12 → #(W ∩ X) = 1 ∧
        ∀ u ∈ R, ∀ v ∈ W \ X, G.Adj u v → f u ∈ W) := by
  have less := (a.smaller m).trans_le (card_le_card s)
  obtain ⟨W,w,nw,p⟩ := b.obstacle less n
  have h := occupied nw
  have i : 0 < #(W ∩ X) := by
    by_contra! z
    have d : Disjoint W X := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
    obtain ⟨g,t⟩ := b.proper (show W ⊂ S from
      ⟨w.trans (a.inside.trans s),fun r => less.not_ge ((card_le_card r).trans (card_le_card w))⟩)
    apply nw
    exact ⟨g,fun _ i _ j e => t i j
      (mem_pairs.mp (a.unmarked d (mem_pairs.mpr ⟨i,j,e⟩))).2.2⟩
  have j : (W \ X).Nonempty := by
    by_contra! z
    have t : W ⊆ X := sdiff_eq_empty_iff_subset.mp z
    have q := (small_pot (compressed G A X f) h ((card_le_card t).trans l)).1
    omega
  refine ⟨W,w,j,?_⟩
  have t := card_le_card (inter_subset_right (s₁ := W) (s₂ := X))
  have g := a.count (W := W) G
  have r := Collapse.loss (W := W) (R := R) (X := X) (f := f) G
  have e := Collapse.sizes w
  have d : #(W ∩ X) = 1 ∨ #(W ∩ X) = 2 ∨ #(W ∩ X) = 3 := by omega
  rw [offDiag_card] at g
  unfold pot at p ⊢
  rcases d with k|k|k
  · rw [k] at g e
    refine ⟨by omega,fun q low => ⟨k,?_⟩⟩
    intro u uR v vW uv
    by_contra z
    have := Collapse.lost_pair uR vW uv (mem_sdiff.mp (Collapse.outside w vW)).2 z
    omega
  · rw [k] at g e
    exact ⟨by omega,fun _ _ => by omega⟩
  rw [k] at g e
  exact ⟨by omega,fun _ _ => by omega⟩

theorem Failure.extend (b : Failure G S) (s : R ⊆ S) (l : 4 ≤ #R)
    {c : V → Fin 3} (p : Proper G R c) :
    ∃ U ⊆ S, R ⊆ U ∧ pot G U ≤ pot G R - 6 ∧
      (4 < pot G U → pot G R ≤ 12 → ∀ u ∈ R, ∀ v ∈ R, (∃ y ∈ U \ R, G.Adj u y) →
        (∃ y ∈ U \ R, G.Adj v y) → c u = c v) := by
  obtain ⟨t⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := ↥R) (by simp; omega)
  let r : Fin 3 → V := fun i => (t i).val
  have ri : Function.Injective r := Subtype.val_injective.comp t.injective
  let X := univ.image r
  have size : #X = 3 := by unfold X; rw [card_image_of_injective _ ri]; simp
  let g : V → V := fun x => if x ∈ R then r (c x) else x
  have a : Collapse S R X g := by
    refine ⟨s,?_,fun u i => by simp [g,i,X],fun u i => by simp [g,i]⟩
    intro u i
    obtain ⟨k,_,rfl⟩ := mem_image.mp i
    exact (t k).property
  have n : ¬ Paint (compressed G S X g) (reduced S R X) := by
    rintro ⟨d,h⟩
    apply b.no
    refine ⟨_,a.color ?_ h⟩
    intro u i v j e
    simp only [g,if_pos i,if_pos j]
    exact ri.ne (p i j e)
  obtain ⟨W,w,_,h,q⟩ := b.lift (Subset.refl S) a size.le (by omega) n
  refine ⟨_,a.lift_subset w,subset_union_left,h,fun bound i u hu v hv hy hz => ?_⟩
  obtain ⟨y,yi,uy⟩ := hy
  obtain ⟨z,zi,vz⟩ := hz
  obtain ⟨o,d⟩ := q bound i
  have ku : g u ∈ W ∩ X := mem_inter.mpr ⟨d u hu y
    ((mem_union.mp (mem_sdiff.mp yi).1).resolve_left (mem_sdiff.mp yi).2) uy,a.move _ hu⟩
  have kv : g v ∈ W ∩ X := mem_inter.mpr ⟨d v hv z
    ((mem_union.mp (mem_sdiff.mp zi).1).resolve_left (mem_sdiff.mp zi).2) vz,a.move _ hv⟩
  have eq := card_le_one.mp o.le _ ku _ kv
  simp only [g,if_pos hu,if_pos hv] at eq
  exact ri eq

theorem Failure.six (b : Failure G S) {R : Finset V} (s : R ⊂ S) (l : 2 ≤ #R) :
    10 < pot G R := by
  by_cases m : #R ≤ 3
  · have := (small_pot G (card_pos.mp (by omega : 0 < #R)) m).2 l
    omega
  obtain ⟨c,p⟩ := b.proper s
  obtain ⟨U,h,r,d,_⟩ := b.extend s.1 (by omega) p
  by_cases t : U = S
  · subst U
    have := b.whole
    omega
  have j : U ⊂ S := ssubset_of_subset_of_ne h t
  have k := Failure.six b j (l.trans (card_le_card r))
  omega
termination_by #S - #R
decreasing_by
  have u : R ⊂ U := ssubset_of_subset_of_ne r (fun e => by rw [e] at d; omega)
  have ui := card_lt_card u
  have uj := card_lt_card j
  omega

theorem Failure.sparse (b : Failure G S) : Sparse G S := by
  intro R s h
  by_cases t : R = S
  · exact t.symm ▸ b.whole
  by_cases l : 2 ≤ #R
  · exact lt_trans (by decide) (b.six (ssubset_of_subset_of_ne s t) l)
  exact lt_of_lt_of_le (by decide) (small_pot G h (by omega)).1

end
end Xu.KY
