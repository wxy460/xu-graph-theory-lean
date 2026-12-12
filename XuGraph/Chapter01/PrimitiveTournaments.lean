import XuGraph.Chapter01.ExtremalPowers

namespace Xu.DGraph
open ExtremalPowers
variable {V E W F : Type*} (D : DGraph V E) (H : DGraph W F)

theorem walk_equiv (e : V ≃ W) (eq : ∀ x y, D.Arc x y ↔ H.Arc (e x) (e y))
    (x y) (k : ℕ) : D.WalkAt x y k ↔ H.WalkAt (e x) (e y) k := by
  induction k generalizing x with
  | zero => rw [walk_zero_iff,walk_zero_iff,e.injective.eq_iff]
  | succ k ih =>
    rw [walk_succ,walk_succ]
    constructor
    · rintro ⟨z,a,w⟩
      exact ⟨e z,(eq _ _).mp a,(ih _).mp w⟩
    rintro ⟨z,a,w⟩
    obtain ⟨u,rfl⟩ := e.surjective z
    exact ⟨u,(eq _ _).mpr a,(ih _).mpr w⟩

theorem all_equiv (e : V ≃ W) (eq : ∀ x y, D.Arc x y ↔ H.Arc (e x) (e y))
    (k : ℕ) : D.AllAt k ↔ H.AllAt k := by
  simp only [AllAt,D.walk_equiv H e eq,e.surjective.forall]

theorem exponent_equiv (e : V ≃ W) (eq : ∀ x y, D.Arc x y ↔ H.Arc (e x) (e y)) :
    (D.Primitive ↔ H.Primitive) ∧ D.exponent = H.exponent := by
  simp only [Primitive,exponent,D.all_equiv H e eq,iff_self,eq_self,and_self]

theorem tournament_no_short_return (t : D.Tournament) {x : V} {k : ℕ}
    (p : 0 < k) (w : D.WalkAt x x k) : 3 ≤ k := by
  by_contra! b
  rcases show k = 1 ∨ k = 2 by omega with rfl|rfl
  · exact D.arc_ne_tournament t (D.walk_one.mp w) rfl
  obtain ⟨y,a,r⟩ := D.walk_succ.mp w
  exact D.tournament_asymm t a (D.walk_one.mp r)

theorem tournament_exponent_lower (t : D.Tournament) (h : D.Primitive) : 3 ≤ D.exponent :=
  D.tournament_no_short_return t (D.exponent_spec h).1
    ((D.exponent_spec h).2 D.vertices.some D.vertices.some)

variable [Fintype V]

theorem tournament_order (t : D.Tournament) (h : D.Primitive) : 4 ≤ D.order := by
  obtain ⟨k,p,w⟩ := h
  obtain ⟨y,a,_⟩ := D.walk_succ.mp
    (show D.WalkAt D.vertices.some D.vertices.some (k-1+1) by
      rw [Nat.sub_add_cancel p];exact w _ _)
  haveI : Nontrivial V := ⟨_,_,D.arc_ne_tournament t a⟩
  obtain ⟨j,lt,c⟩ := D.short_cycle ⟨k,p,w⟩ (Fintype.one_lt_card_iff_nontrivial.mpr inferInstance)
  have pos := c.bound.1
  obtain ⟨x,q,_,e⟩ := c
  have := D.tournament_no_short_return t (x := x) pos ⟨q,e⟩
  omega

theorem four_label (t : D.Tournament) (n : D.order = 4) {x y z w : V}
    (a : D.Arc x y) (b : D.Arc y z) (c : D.Arc z w) (d : D.Arc w x)
    (u : D.Arc z x) (v : D.Arc w y) :
    ∃ e : Fin 4 ≃ V, ∀ i j, (G 2 true).Arc i j ↔ D.Arc (e i) (e j) := by
  let f : Fin 4 → V := ![x,y,z,w]
  have adj (i j : Fin 4) (h : (G 2 true).Arc i j) : D.Arc (f i) (f j) := by
    rw [Matrices.diagram_arc] at h
    fin_cases i <;> fin_cases j <;>
      first | exact a | exact b | exact c | exact d | exact u | exact v | exact (Bool.false_ne_true h).elim
  have tc : (G 2 true).Tournament := Matrices.diagram_tournament _
    (by decide +kernel) (by decide +kernel)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    rcases (G 2 true).comparable tc i j ne with h|h
    · exact D.arc_ne_tournament t (adj _ _ h) eq
    exact D.arc_ne_tournament t (adj _ _ h) eq.symm
  let e : Fin 4 ≃ V := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,(Fintype.card_fin 4).trans n.symm⟩)
  refine ⟨e,fun i j => ⟨adj i j,fun h => ?_⟩⟩
  exact ((G 2 true).comparable tc i j (fun q => D.arc_ne_tournament t h (congrArg e q))).resolve_right
    (fun r => D.tournament_asymm t h (adj _ _ r))

theorem four_tournament (t : D.Tournament) (s : D.Strong) (n : D.order = 4) :
    ∃ e : Fin 4 ≃ V, ∀ i j, (G 2 true).Arc i j ↔ D.Arc (e i) (e j) := by
  obtain ⟨x⟩ := D.vertices
  obtain ⟨p,_,e⟩ := D.moon t s x 4 (by decide) n.ge
  obtain ⟨y,a,r⟩ := D.walk_succ.mp (show D.WalkAt x x 4 from ⟨p,e⟩)
  obtain ⟨z,b,r⟩ := D.walk_succ.mp r
  obtain ⟨w,c,r⟩ := D.walk_succ.mp r
  have d := D.walk_one.mp r
  have zx : z ≠ x := fun h => D.tournament_asymm t a (h ▸ b)
  have wy : w ≠ y := fun h => D.tournament_asymm t b (h ▸ c)
  rcases D.comparable t z x zx with u|u <;> rcases D.comparable t w y wy with v|v
  · exact D.four_label t n a b c d u v
  · exact D.four_label t n d a b c v u
  · exact D.four_label t n b c d a v u
  · exact D.four_label t n c d a b u v

theorem exponent_four (t : D.Tournament) (s : D.Strong) (n : D.order = 4) :
    D.Primitive ∧ D.exponent = 9 := by
  obtain ⟨e,eq⟩ := D.four_tournament t s n
  obtain ⟨h,k⟩ := (G 2 true).exponent_equiv D e eq
  exact ⟨h.mp (ExtremalPowers.primitive _ _),k.symm.trans (le_antisymm (upper_B 2) (lower_B 2))⟩

theorem exponent_large (t : D.Tournament) (s : D.Strong) (n : 5 ≤ D.order) :
    D.Primitive ∧ D.exponent ≤ D.order+2 := by
  obtain ⟨d,hd⟩ := ENat.ne_top_iff_exists.mp (D.diameter_finite.mpr s)
  have a : D.AllAt (d+3) := D.walk_diameter_add_three t s n hd.symm
  have le : d ≤ D.order-1 := ENat.coe_le_coe.mp (hd.le.trans
    (Chain.diameter_bound (Chain.diameter_finite.mp (D.diameter_finite.mpr s))))
  exact ⟨⟨_,by omega,a⟩,(D.exponent_le (by omega) a).trans (by omega)⟩

theorem primitive_tournament (t : D.Tournament) :
    D.Primitive ↔ D.Strong ∧ 4 ≤ D.order := by
  refine ⟨fun h => ⟨D.primitive_strong h,D.tournament_order t h⟩,fun ⟨s,n⟩ => ?_⟩
  rcases n.eq_or_lt with e|l
  · exact (D.exponent_four t s e.symm).1
  exact (D.exponent_large t s l).1

end Xu.DGraph
