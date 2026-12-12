import XuGraph.Chapter03.SplitHubs
import XuGraph.Chapter03.DualObstructions

namespace Xu.UGraph
open Set
open scoped Classical
universe u
variable {V : Type u} {E : Type*} {G : UGraph V E}

theorem wagner_induction (n : ℕ) : WagnerBelow.{u} n := by
  induction n with
  | zero => intro _ _ _ _ _ h;exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro V E G _ _ bound s q
    by_cases small : G.order ≤ 5
    · exact (wagner_five small).mpr q
    have step : WagnerBelow.{u} G.order :=
      fun L _ _ l => ih L (by omega)
    by_cases r : G.Robust univ
    · by_cases p : ∀ x y, G.Joined ({x,y} : Set V)ᶜ
      · have t : G.ThreeConnected := by
          refine ⟨by omega,r.block.1,fun x => ?_,p⟩
          simpa using p x x
        exact t.wagner_step s (by omega) q step
      push Not at p
      obtain ⟨x,y,k⟩ := p
      have l : x ≠ y := by
        rintro rfl
        apply k
        rw [show ({x,x} : Set V)ᶜ = univ \ {x} by ext;simp]
        exact r.2.2 x
      exact pair_cut_planar step q r l (by rwa [away_compl])
    apply PlanarOn.whole
    apply G.planarOn_of_robust univ ⟨G.vertices.some,trivial⟩
    intro S _ h
    have m : S ⊂ univ := ssubset_univ_iff.mpr (by rintro rfl;exact r h)
    let J := Subgraph.induced G.Inc S h.1
    have l : (G.restrict J).order < G.order := by
      change Fintype.card J.verts < Fintype.card V
      rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,← ncard_univ]
      exact ncard_lt_ncard m
    exact planarOn_of_full J (fun _ b => b)
      (step (G.restrict J) l (restrict_simple s J) (q.descend (.restrict G J)))

variable [Finite V] [Finite E]

theorem NoWagner.planar (q : G.NoWagner) : G.Planar := by
  letI := Fintype.ofFinite V
  exact WagnerBelow.all (wagner_induction (G.order+1)) (Nat.lt_succ_self _) q

theorem wagner (G : UGraph V E) : G.Wagner := ⟨Planar.no_wagner,NoWagner.planar⟩

theorem whitney_planarity (G : UGraph V E) : G.Whitney := G.wagner.whitney

omit [Finite E] in
theorem mac_lane (G : UGraph V E) [Fintype E] [DecidableEq V] [DecidableEq E] : G.MacLane :=
  G.wagner.maclane

end Xu.UGraph
