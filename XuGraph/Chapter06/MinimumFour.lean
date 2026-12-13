import XuGraph.Chapter06.Unavoidable

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type} {G : UGraph V E} {H : UGraph W F} {r x y z : V} {k : ℕ}

def SmallerFour (n : ℕ) := ∀ {X A : Type} [Fintype X] [Fintype A] (K : UGraph X A),
  K.order < n → K.Simple → K.Planar → K.Colorable 4

def MinimumFour (G : UGraph V E) [Fintype V] :=
  G.Simple ∧ G.Planar ∧ ¬ G.Colorable 4 ∧ SmallerFour G.order

def DiskPattern.Reducible (C : DiskPattern) :=
  ∀ {X A : Type} [Fintype X] [Fintype A] (K : UGraph X A), K.MinimumFour → ¬ C.Occurs K

namespace MinimumFour

variable [Fintype V] [Fintype E]

omit [Fintype E] in
theorem order (h : G.MinimumFour) : 5 ≤ G.order := by
  by_contra! n
  exact h.2.2.1 ((Loopless.order_colorable (G := G) h.1.1).mono (by omega))

theorem chi (h : G.MinimumFour) : G.HasChromaticNumber 5 :=
  has_chi_succ.mpr ⟨h.2.1.five_color h.1.1,h.2.2.1⟩

theorem criterion : G.MinimumFour ↔ G.Simple ∧ G.Planar ∧ G.chi = 5 ∧
    ∀ {X A : Type} [Fintype X] [Fintype A] (K : UGraph X A),
      K.order < G.order → K.Loopless → K.Planar → K.chi ≤ 4 := by
  constructor
  · refine fun h => ⟨h.1,h.2.1,h.chi.unique,?_⟩
    intro X A _ _ K u l p
    letI := Fintype.ofFinite {z : Sym2 X // z ∈ range K.ends ∧ ¬z.IsDiag}
    have m := h.2.2.2 K.simpleCore u K.simpleCore_simple (K.simpleCore_minor.planar p)
    exact l.chi_le.mpr (m.pull id fun x y a => (K.simpleCore_adj x y).mpr ⟨a,l.ne a⟩)
  rintro ⟨s,p,t,b⟩
  refine ⟨s,p,?_,?_⟩
  · intro k
    have := (Loopless.chi_le s.1).mpr k
    omega
  intro X A _ _ K u l e
  exact (Loopless.chi_le l.1).mp (b K u l.1 e)

theorem triangulates (h : G.MinimumFour) :
    ∃ (A : Type) (_ : Fintype A) (K : UGraph V A), K.MinimumFour ∧ K.MaximalPlanar ∧ G.Spans K := by
  obtain ⟨_,A,K,w,m,j,u⟩ := (triangulates_iff h.1 h.2.1).mpr ((by decide : 3 ≤ 5).trans h.order)
  exact ⟨A,Fintype.ofFinite A,K,⟨m.1,m.2.1,fun c =>
    h.2.2.1 (c.pull id fun _ _ ⟨e,d⟩ => ⟨j e,(u e).trans d⟩),h.2.2.2⟩,m,j,u⟩

theorem paint (h : G.MinimumFour) {S : Set V} (n : S ≠ univ) : G.Paintable 4 S := by
  rcases S.eq_empty_or_nonempty with rfl|q
  · exact ⟨fun _ => 0,fun _ i => i.elim⟩
  let J := Subgraph.induced G.Inc _ q
  obtain ⟨x,_,a⟩ := Set.not_subset.mp (show ¬ univ ⊆ S from fun i => n (Set.eq_univ_of_univ_subset i))
  have t : (G.restrict J).order < G.order := Fintype.card_subtype_lt (x := x)
    (p := (· ∈ J.verts)) a
  exact (paintable_iff q).mpr (h.2.2.2 _ t (restrict_simple h.1 J) (h.2.1.restrict J))

theorem delete (h : G.MinimumFour) (r : V) : G.Paintable 4 {r}ᶜ :=
  h.paint (fun w => (show r ∈ ({r}ᶜ : Set V) by rw [w];trivial) rfl)

theorem four_neighbors (h : G.MinimumFour) (r : V) : 4 ≤ G.degree r := by
  rw [← G.lastSet_card h.1]
  by_contra! q
  obtain ⟨_,k⟩ := h.delete r
  exact q.ne (k.injective_neighbors h.1.1 q.le h.2.2.1).2

theorem no_Q (h : G.MinimumFour) : ¬ (DiskPattern.round 1).Occurs G := by
  intro t
  obtain ⟨r,a,d,b,c⟩ := (DiskPattern.round_iff h.1).mp t
  have w : Fary.Belt G r [a 0,a 1,a 2,a 3] := by
    refine ⟨?_,?_,?_,?_⟩
    · exact List.Nodup.map d (show ([0,1,2,3] : List (WheelIndex 1)).Nodup by decide)
    · intro v
      rw [b]
      simp only [List.mem_cons,List.not_mem_nil,or_false,mem_range]
      constructor
      · rintro (rfl|rfl|rfl|rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
        exact ⟨3,rfl⟩
      rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · exact .cons_cons (c 0) (.cons_cons (c 1) (.cons_cons (c 2) (.singleton _)))
    · intro x y p q
      obtain rfl : a 0 = x := Option.some.inj p
      obtain rfl : a 3 = y := Option.some.inj q
      exact c 3
  exact h.2.2.1 (belt_four h.1 h.2.1 w (h.delete r))

theorem no_P (h : G.MinimumFour) : ¬ (DiskPattern.round 0).Occurs G := by
  intro t
  obtain ⟨r,a,d,b,_⟩ := (DiskPattern.round_iff h.1).mp t
  have q : {v | G.Adj r v} = range a := Set.ext b
  have u := h.four_neighbors r
  rw [← neighbor_count h.1,q] at u
  rw [Set.ncard_range_of_injective d] at u
  simp [WheelIndex] at u

end MinimumFour

end

end Xu.UGraph
