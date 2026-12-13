import XuGraph.Chapter04.TileStrips

namespace Xu.Tiling.Squared
open Finset
open scoped Classical
noncomputable section
variable {E : Type*} [Fintype E] (R : Squared E)

def Overlap (S : Finset E) := ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ ∃ x, R.Above i x ∧ R.Above j x

theorem strip_restrict {S : Finset E} {a b} (h : R.Strip S a b)
    (P : E → Prop) [DecidablePred P]
    (keep : ∀ i ∈ S, P i → ∀ j ∈ S, ∀ x, R.Above i x → R.Above j x → P j) :
    R.Strip (S.filter P) a b := by
  refine ⟨h.1,fun i m x k y => ?_⟩
  obtain ⟨mi,pi⟩ := mem_filter.mp m
  rw [← h.2 i mi x k y]
  apply sum_subset (filter_subset P S)
  intro j mj d
  rw [Tile.footprint _ (R.side_pos j),if_neg]
  exact fun q => d (mem_filter.mpr ⟨mj,keep i mi pi j mj x k ⟨q.1,q.2.1⟩⟩)

theorem overlap_compound {S : Finset E} (sub : S ⊂ univ) {a b}
    (h : R.Strip S a b) (m : R.Overlap S) : R.Compound := by
  let A := S.powerset.filter fun B => R.Strip B a b ∧ R.Overlap B
  obtain ⟨B,t,k⟩ := exists_min_image A card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h,m⟩⟩
  obtain ⟨inc,hs,i,mi,j,mj,d,z,f,g⟩ := mem_filter.mp t
  have s := mem_powerset.mp inc
  have sizes : 2 ≤ B.card := one_lt_card.mpr ⟨i,mi,j,mj,d⟩
  obtain ⟨u,p,lo⟩ := exists_min_image B (fun i => (R.tile i).left) ⟨i,mi⟩
  obtain ⟨v,q,hi⟩ := exists_max_image B (fun i => (R.tile i).right) ⟨i,mi⟩
  refine ⟨B,Finset.ssubset_of_subset_of_ssubset s sub,sizes,_,_,a,b,R.strip_rectangle hs
    ((lo v q).trans_lt (R.above_left v).2) (fun e e' => ⟨lo e e',hi e e'⟩) ?_⟩
  intro x l r
  by_contra! n
  have sep (e) (me : e ∈ B) (e' : (R.tile e).left ≤ x) : (R.tile e).right ≤ x :=
    le_of_not_gt fun o => n e me ⟨e',o⟩
  let P (e : E) := ((R.tile e).left ≤ x ↔ z ≤ x)
  have same (e) (me : e ∈ B) (y) (c : R.Above e y) : (R.tile e).left ≤ x ↔ y ≤ x :=
    ⟨fun t => c.2.le.trans (sep e me t),fun t => c.1.trans t⟩
  have t' : B.filter P ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.trans (filter_subset P B) s),
      R.strip_restrict hs P ?_,i,mem_filter.mpr ⟨mi,same i mi z f⟩,
      j,mem_filter.mpr ⟨mj,same j mj z g⟩,d,z,f,g⟩
    intro e me c e' me' y i' j'
    exact (same e' me' y j').trans (((same e me y i').symm).trans c)
  have all := eq_of_subset_of_card_le (filter_subset P B) (k _ t')
  have every (e) (me : e ∈ B) : P e := (mem_filter.mp (all.symm ▸ me : e ∈ B.filter P)).2
  exact r.not_ge (sep v q ((every v q).mpr ((every u p).mp l)))

end
end Xu.Tiling.Squared
