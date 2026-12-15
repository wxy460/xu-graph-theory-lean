import XuGraph.Chapter06.MarkBounds

namespace Xu.UGraph
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {x y z v w u t : V} {e f g r : E} {C : Set E}
open Finset
variable [Fintype V] [Fintype E] [DecidableEq V]
variable {k m n : ℕ} {U W : Finset V}

def DoubleTriangle (G : UGraph V E) (e : E) :=
  ∃ x y, G.ends e = s(x,y) ∧ ¬G.AtMostTriangle x y

noncomputable def doubled (G : UGraph V E) : Finset E :=
  univ.filter G.DoubleTriangle

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_doubled : e ∈ G.doubled ↔ G.DoubleTriangle e := by
  simp [doubled]

omit [Fintype V] [DecidableEq V] in
theorem doubled_mono (G : UGraph V E) (S : Finset E) :
    (G.onEdges S).doubled.card ≤ G.doubled.card := by
  have a : (G.onEdges S).doubled.image Subtype.val ⊆ G.doubled := by
    intro e m
    obtain ⟨i,p,rfl⟩ := mem_image.mp m
    obtain ⟨x,y,q,r⟩ := mem_doubled.mp p
    refine mem_doubled.mpr ⟨x,y,q,fun h => r ?_⟩
    have lift {u v : V} (b : (G.onEdges S).Adj u v) : G.Adj u v := by
      obtain ⟨j,w⟩ := b
      exact ⟨j.val,w⟩
    exact fun v w c d f g => h v w (lift c) (lift d) (lift f) (lift g)
  have z := card_le_card a
  rwa [card_image_of_injective _ Subtype.val_injective] at z

omit [Fintype E] [DecidableEq V] in
theorem order_busy_lt (n : G.busy.Nonempty) : G.order < G.busy.card + G.components := by
  obtain ⟨v,m⟩ := n
  let f : {x // x ∉ G.busy} → Quotient G.related := fun x => Quotient.mk G.related x.1
  have sep {x y : V} (t : Quotient.mk G.related x = Quotient.mk G.related y)
      (b : y ∉ G.busy) : x = y := by
    have j : Relation.ReflTransGen G.Adj x y := Quotient.exact t
    cases j with
    | refl => rfl
    | tail _ a => exact (b (mem_busy.mpr ⟨_,G.adj_symm a⟩)).elim
  have h : Function.Injective f := fun x y t => Subtype.ext (sep t y.property)
  have j : ¬Function.Surjective f := by
    intro u
    obtain ⟨x,t⟩ := u (Quotient.mk G.related v)
    exact x.property ((sep t.symm x.property) ▸ m)
  letI := Fintype.ofFinite (Quotient G.related)
  have q := Fintype.card_lt_of_injective_not_surjective f h j
  rw [← Nat.card_eq_fintype_card (α := Quotient G.related),Fintype.card_subtype] at q
  change _ < G.components at q
  have r := card_filter_add_card_filter_not (s := univ) (fun x => x ∈ G.busy)
  rw [filter_mem_eq_inter,univ_inter,card_univ] at r
  unfold order
  omega

omit [DecidableEq V] in
theorem Planar.doubled_bound (p : G.Planar) (s : G.Simple) (n : 4 ≤ G.busy.card) :
    5*G.size + 24 ≤ 12*G.busy.card + G.doubled.card := by
  obtain ⟨R⟩ := p
  have a := order_busy_lt (card_pos.mp (show 0 < G.busy.card by omega))
  have b := R.euler_components
  by_cases h : 3 ≤ R.faceCount
  · have m (e : E) : 1 ≤ R.longSides e + (if G.DoubleTriangle e then 1 else 0) := by
      split
      · omega
      next ne =>
        obtain ⟨⟨x,y⟩,r⟩ := Sym2.mk_surjective (G.ends e)
        change s(x,y) = _ at r
        rw [add_zero]
        exact R.longSides_pos h s r.symm (by
          by_contra c
          exact ne ⟨x,y,r.symm,c⟩)
    have z := sum_le_sum (s := univ) fun e _ => m e
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,← sum_filter,
      sum_const,smul_eq_mul,mul_one] at z
    change G.size ≤ _ + G.doubled.card at z
    have l := R.longSides_bound (by omega) s
    omega
  omega

end Xu.UGraph
