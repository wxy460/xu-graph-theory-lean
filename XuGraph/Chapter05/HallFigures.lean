import XuGraph.Chapter05.MatchTable

namespace Xu

namespace Figure51

def a : MatchTable 5 5 12 where
  edges := ![(0,1),(0,2),(1,0),(1,1),(1,3),(1,4),(2,1),(2,2),(3,1),(3,2),(4,3),(4,4)]
  chosen := {0,2,7,11}
  S := {0,2,3}

def b : MatchTable 5 5 14 where
  edges := ![(0,1),(0,2),(0,3),(1,0),(1,3),(1,4),(2,1),(2,2),(3,1),(3,2),(3,3),(3,4),(4,3),(4,4)]
  chosen := {2,3,7,8,13}
  S := Finset.univ

theorem left : a.G.MaximumMatching a.chosen ∧ a.G.matchNumber = 4 ∧
    ¬ ∃ M, a.G.PerfectMatching M := by
  have v : a.Valid := by decide +kernel
  have q := (a.optimal v).1
  exact ⟨q,q.number.trans ((Set.ncard_coe_finset _).trans (by decide)),a.no_perfect v (by decide)⟩

theorem right : b.G.PerfectMatching b.chosen ∧ b.G.MaximumMatching b.chosen := by
  have v : b.Valid := by decide +kernel
  exact ⟨(b.perfect v).mpr (by decide),(b.optimal v).1⟩

end Figure51

namespace Figure52

def D : MatchTable 5 6 10 where
  edges := ![(0,1),(1,0),(1,2),(1,3),(1,5),(2,2),(2,5),(3,4),(4,4),(4,5)]
  chosen := {0,1,5,7,9}
  S := {3,4}

theorem result : D.G.MaximumMatching D.chosen ∧ D.G.MinimumCover (D.covered D.S) ∧
    D.N D.S = {4,5} ∧ D.G.Saturates D.chosen D.B.X ∧
    Chain.zeta D.B.network.step UGraph.Sides.start UGraph.Sides.stop = 5 ∧
    Chain.kappa D.B.network.step UGraph.Sides.start UGraph.Sides.stop = 5 := by
  have v : D.Valid := by decide +kernel
  have p := D.paths v
  rw [show D.chosen.card = 5 by decide] at p
  refine ⟨(D.optimal v).1,(D.optimal v).2,by decide,?_,p⟩
  rw [D.B.saturation (D.matching v).free,Set.ncard_coe_finset,MatchTable.B,
    Set.ncard_range_of_injective Sum.inl_injective,Nat.card_fin]
  decide

end Figure52

namespace Figure53

def D : MatchTable 5 5 12 where
  edges := ![(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,3),(2,4),(3,3),(3,4),(4,3),(4,4)]
  chosen := {0,4,6,9}
  S := {2,3,4}

theorem result : D.G.Simple ∧ D.G.Bipartite ∧ D.G.minDegree = 5/2 ∧
    D.N D.S = {3,4} ∧ D.G.matchNumber = 4 ∧ ¬ ∃ M, D.G.PerfectMatching M := by
  have v : D.Valid := by decide +kernel
  refine ⟨D.simple v,UGraph.Sides.iff_bipartite.mp ⟨D.B⟩,?_,by decide,
    (D.optimal v).1.number.trans ((Set.ncard_coe_finset _).trans (by decide)),D.no_perfect v (by decide)⟩
  refine le_antisymm ((Finset.inf'_le D.G.degree (Finset.mem_univ (.inl 2))).trans ?_)
    (Finset.le_inf' Finset.univ_nonempty D.G.degree (fun i _ => ?_))
  · decide +kernel
  exact (by decide +kernel : ∀ x, 5/2 ≤ D.G.degree x) i

end Figure53
end Xu
