import XuGraph.Chapter03.OuterReduction

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E}

theorem outer_simple_aux (k : ℕ) :
    ∀ {V : Type u} {E : Type v} (G : UGraph V E) [Fintype V] [Fintype E],
    G.order < k → G.Simple → G.NoOuterMinor → G.Outerplanar := by
  induction k with
  | zero => intro V E G _ _ h;exact (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro V E G _ _ n s q
    by_cases b : G.order ≤ 4
    · exact (chartrand_four b).mpr q.no_subdivision
    by_cases h : G.Robust univ
    · exact outer_robust_step h (by omega) s q (fun L _ _ l => ih L (by omega))
    apply outer_of_robust
    intro T r
    have m : T ⊂ univ := ssubset_univ_iff.mpr (by rintro rfl;exact h r)
    let J := Subgraph.induced G.Inc T r.1
    letI := Fintype.ofFinite J.verts
    letI := Fintype.ofFinite J.edges
    have l : (G.restrict J).order < G.order := by
      change Fintype.card J.verts < Fintype.card V
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,← ncard_univ]
      exact ncard_lt_ncard m
    exact ih (G.restrict J) (by omega) (restrict_simple s J) (q.descend (.restrict G J))

def simpleCore (G : UGraph V E) : UGraph V {p : Sym2 V // p ∈ range G.ends ∧ ¬p.IsDiag} :=
  ⟨G.vertices,Subtype.val⟩

theorem simpleCore_simple (G : UGraph V E) : G.simpleCore.Simple :=
  ⟨fun e => e.property.2,Subtype.val_injective⟩

theorem simpleCore_adj (G : UGraph V E) (x y : V) :
    G.simpleCore.Adj x y ↔ G.Adj x y ∧ x ≠ y := by
  constructor
  · intro h
    refine ⟨?_,distinct_adj G.simpleCore_simple h⟩
    obtain ⟨e,m⟩ := h
    obtain ⟨f,l⟩ := e.property.1
    exact ⟨f,l.trans m⟩
  rintro ⟨h,n⟩
  exact ⟨⟨s(x,y),h,mt Sym2.mk_isDiag_iff.mp n⟩,rfl⟩

theorem simpleCore_minor (G : UGraph V E) : G.simpleCore.MinorOf G :=
  MinorOf.of_adj G.simpleCore_simple (Function.Embedding.refl _)
    (fun u v a => ((G.simpleCore_adj u v).mp a).1)

variable [Finite V] [Finite E]

theorem NoOuterMinor.outer (q : G.NoOuterMinor) : G.Outerplanar := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite {p : Sym2 V // p ∈ range G.ends ∧ ¬p.IsDiag}
  have a := outer_simple_aux (G.simpleCore.order+1) G.simpleCore (Nat.lt_succ_self _)
    G.simpleCore_simple (q.descend G.simpleCore_minor)
  exact a.of_adj (Function.Embedding.refl _) (fun x y n h => (G.simpleCore_adj x y).mpr ⟨h,n⟩)

theorem outer_minor_iff (G : UGraph V E) : G.Outerplanar ↔ G.NoOuterMinor :=
  ⟨Outerplanar.no_outer_minor,NoOuterMinor.outer⟩

theorem chartrand_harary (G : UGraph V E) : G.ChartrandHarary :=
  G.outer_minor_iff.trans G.outer_forbidden_iff

theorem wagner_apex (G : UGraph V E) : G.apex.Wagner :=
  G.outer_iff_apex.symm.trans (G.outer_minor_iff.trans G.no_outer_minor_iff)

end Xu.UGraph
