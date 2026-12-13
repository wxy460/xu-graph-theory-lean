import XuGraph.Chapter03.PairPasting
import XuGraph.Chapter03.SubcubicCriteria
import XuGraph.Chapter04.TutteContraction
import XuGraph.Chapter06.ColorBlocks

namespace Xu.UGraph
open Set
open scoped Classical
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {x y : V} {A S : Set V}

theorem kfour_contraction (n : ℕ) :
    ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V],
      G.order < n → G.KConnected 3 → Kfour.MinorOf G := by
  induction n with
  | zero => intro _ _ _ _ h; exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E G _ b t
    by_cases p : 5 ≤ G.order
    · obtain ⟨e,x,y,d,h,k⟩ := G.tutte_contraction t p
      have lt : (G.contractEdge e d h).order < G.order :=
        Fintype.card_subtype_lt (x := y) (p := (· ≠ y)) (fun m => m rfl)
      exact .contract d h (ih _ (by omega) k)
    have lo := (G.three_connected.mp t).1
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin 4) ≤ Fintype.card V by rw [Fintype.card_fin];exact lo)
    apply MinorOf.of_adj Grid.k4_complete.1 f
    intro a c m
    by_contra q
    have d := f.injective.ne (Loopless.ne (G := Kfour) Grid.k4_complete.1.1 m)
    obtain ⟨T,r,j⟩ := Chain.absent_separator (R := G.step) d q
    have le : G.order - 2 ≥ 3 := t.trans
      ((Chain.Disconnects.bound (S := T) ⟨_,_,r⟩).trans j.le)
    omega

theorem ThreeConnected.kfour [Fintype V] (t : G.ThreeConnected) :
    G.ContainsSubdivision Kfour :=
  (subcubic_minor_iff Grid.k4_complete.1 k4_subcubic).mp
    (kfour_contraction (G.order+1) G (Nat.lt_succ_self _) (G.three_connected.mpr t))

theorem pairSide_colors (l : G.Loopless) (n : x ≠ y) (i : x ∈ S) (j : y ∈ S)
    (a : (G.pairSide S i j).Colorable 3) :
    ∃ c : V → Fin 3, G.ProperOn S c ∧ InjOn c {x,y} := by
  obtain ⟨b,g⟩ := a
  let c (v : V) := if m : v ∈ S then b ⟨v,m⟩ else 0
  have d : c x ≠ c y := by
    simp only [c,dif_pos i,dif_pos j]
    exact g _ _ ((G.pairSide_adj i j _ _).mpr
      ⟨.inr (.inl ⟨rfl,rfl⟩),fun h => n (congrArg Subtype.val h)⟩)
  refine ⟨c,?_,?_⟩
  · intro u a v z e
    simp only [c,dif_pos a,dif_pos z]
    exact g _ _ ((G.pairSide_adj i j _ _).mpr
      ⟨.inl e,fun h => l.ne e (congrArg Subtype.val h)⟩)
  rintro _ (rfl|rfl) _ (rfl|rfl) h
  · rfl
  · exact (d h).elim
  · exact (d h.symm).elim
  rfl

def ThreePaintBelow (n : ℕ) := ∀ {Y I : Type u} (K : UGraph Y I) [Fintype Y] [Fintype I],
    K.order < n → K.Simple → ¬ Kfour.MinorOf K → K.Colorable 3

theorem pairSide_three [Fintype V] (ih : ThreePaintBelow.{u} G.order)
    (p : ¬ Kfour.MinorOf G) (r : G.Robust univ) (n : x ≠ y) (i : x ∈ S) (j : y ∈ S)
    (h : A.Nonempty) (s : A ⊆ away x y) (c : G.Joined A) (g : G.StableOn (away x y) (· ∈ A))
    (d : Disjoint A S) : (G.pairSide S i j).Colorable 3 := by
  obtain ⟨l,t⟩ := r.pair_link n h s g
  obtain ⟨v,m⟩ := h
  let K := G.pairSide S i j
  have a : K.order < G.order := Fintype.card_subtype_lt (x := v)
    (p := (· ∈ S)) (disjoint_left.mp d m)
  exact ih K a (simpleCore_simple _) fun z => p (z.trans (pairSide_minor i j n d c l t))

theorem pair_cut_three [Fintype V] (ih : ThreePaintBelow.{u} G.order)
    (p : ¬ Kfour.MinorOf G) (l : G.Loopless) (r : G.Robust univ) (n : x ≠ y)
    (q : ¬G.Joined (away x y)) : G.Colorable 3 := by
  letI := G.vertices
  obtain ⟨A,B,a,b,h,k,d,c,j,f,g⟩ := split_islands q
  let S := insert x (insert y A)
  let T := Aᶜ
  have i : x ∈ S := .inl rfl
  have o : y ∈ S := .inr (.inl rfl)
  have u : x ∈ T := fun e => (h e).1 rfl
  have v : y ∈ T := fun e => (h e).2 rfl
  have e : Disjoint B S := by
    apply disjoint_left.mpr
    rintro z m (t|t|t)
    · exact (k m).1 t
    · exact (k m).2 t
    exact disjoint_left.mp d t m
  obtain ⟨b₁,p₁,t₁⟩ := pairSide_colors l n i o (pairSide_three ih p r n i o b k j g e)
  obtain ⟨b₂,p₂,t₂⟩ := pairSide_colors l n u v
    (pairSide_three ih p r n u v a h c f disjoint_compl_right)
  obtain ⟨σ,m⟩ := match_palette t₁ t₂
  let C (z : V) := if z ∈ A then σ (b₁ z) else b₂ z
  have left (z) (a : z ∈ S) : C z = σ (b₁ z) := by
    by_cases t : z ∈ A
    · exact if_pos t
    refine (if_neg t).trans (m z ?_).symm
    rcases a with w|w|w
    · exact .inl w
    · exact .inr w
    contradiction
  have inside (z w) (a : z ∈ A) (b : G.Adj z w) : w ∈ S := by
    by_cases g : w = x
    · exact .inl g
    by_cases m : w = y
    · exact .inr (.inl m)
    exact .inr (.inr ((f _ (h a) w ⟨g,m⟩ b).mp a))
  have diff (z w) (a : z ∈ A) (t : G.Adj z w) : C z ≠ C w := by
    have s : z ∈ S := .inr (.inr a)
    have m := inside z w a t
    rw [left _ s,left _ m]
    exact σ.injective.ne (p₁ _ s _ m t)
  refine ⟨C,fun z w t => ?_⟩
  by_cases α : z ∈ A
  · exact diff z w α t
  by_cases β : w ∈ A
  · exact (diff w z β (G.adj_symm t)).symm
  simp only [C,if_neg α,if_neg β]
  exact p₂ z α w β t

theorem three_paint_step [Fintype V] [Finite E] (ih : ThreePaintBelow.{u} G.order)
    (l : G.Loopless) (p : ¬ Kfour.MinorOf G) : G.Colorable 3 := by
  by_contra m
  have a : 4 ≤ G.chi := Nat.lt_of_not_ge (fun h => m (l.chi_le.mp h))
  obtain ⟨H,t⟩ := l.chi_spec.critical (by omega)
  let K := G.restrict H
  have z : ¬ Kfour.MinorOf K := fun e => p (e.trans (.restrict G H))
  have r := t.robust
  have i : K.order ≤ G.order := Fintype.card_subtype_le _
  by_cases j : ∀ x y, K.Joined ({x,y} : Set H.verts)ᶜ
  · have w : K.ThreeConnected :=
      ⟨a.trans t.value.order_le,r.block.1,fun x => by simpa using j x x,j⟩
    exact z (kfour_contraction (K.order+1) K (Nat.lt_succ_self _) (K.three_connected.mpr w))
  push Not at j
  obtain ⟨x,y,g⟩ := j
  have n : x ≠ y := by
    rintro rfl
    apply g
    rw [show ({x,x} : Set H.verts)ᶜ = univ \ {x} by ext;simp]
    exact r.2.2 x
  have b := pair_cut_three (fun L _ _ k => ih L (k.trans_le i)) z t.simple.1 r n
    (by rwa [away_compl])
  exact m (l.chi_le.mp (t.value.2 b))

theorem three_paint_induction (n : ℕ) : ThreePaintBelow.{u} n := by
  induction n with
  | zero => intro _ _ _ _ _ h;exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E G _ _ b s p
    exact three_paint_step (fun K _ _ a => ih K (by omega)) s.1 p

theorem HasChromaticNumber.dirac_subdivision [Fintype V] [Finite E] {k : ℕ}
    (h : G.HasChromaticNumber k) (b : 4 ≤ k) : G.ContainsSubdivision Kfour := by
  apply (subcubic_minor_iff Grid.k4_complete.1 k4_subcubic).mp
  by_contra p
  have t := h.2 (three_paint_step (three_paint_induction _) (Colorable.loopless h.1) p)
  omega

end Xu.UGraph
