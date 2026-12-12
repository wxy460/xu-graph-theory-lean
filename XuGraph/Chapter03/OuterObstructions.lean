import XuGraph.Chapter03.ApexModels
import Mathlib.Data.Fin.Embedding

namespace Xu.Grid
open UGraph

def k4E (i : Fin 6) : Fin 4 × Fin 4 :=
  ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Fin 4 × Fin 4)).get i

def k4P (i : Fin 4) : Point := ![(0,0),(6,0),(3,6),(3,2)] i

theorem k4OK : test k4E k4P := by decide +kernel

theorem k4_complete : (graph k4E).Complete := by
  refine ⟨simple k4OK,?_⟩
  unfold Adj
  decide +kernel

end Xu.Grid

namespace Xu.UGraph
open Set

abbrev Kfour := Grid.graph Grid.k4E
abbrev KtwoThree := completeBipartite (Fin 2) (Fin 3)

theorem k23_simple : KtwoThree.Simple := by
  refine ⟨fun _ h => ?_,?_⟩
  · simp [Loop,KtwoThree,completeBipartite] at h
  intro a b h
  change s(Sum.inl a.1,Sum.inr a.2) = s(Sum.inl b.1,Sum.inr b.2) at h
  rcases Sym2.eq_iff.mp h with ⟨u,v⟩|⟨u,_⟩
  · exact Prod.ext (Sum.inl.inj u) (Sum.inr.inj v)
  contradiction

def apex23 : Fin 3 ⊕ Fin 3 → Option (Fin 2 ⊕ Fin 3)
  | .inl i => ![none,some (.inl 0),some (.inl 1)] i
  | .inr j => some (.inr j)

theorem k23_forbidden : (biclique (Fin 3)).MinorOf KtwoThree.apex := by
  let φ : Fin 3 ⊕ Fin 3 ↪ Option (Fin 2 ⊕ Fin 3) := ⟨apex23,by
    unfold Function.Injective
    decide +kernel⟩
  have h : ∀ x y, (biclique (Fin 3)).Adj x y → KtwoThree.apex.Adj (φ x) (φ y) := by
    unfold Adj
    decide +kernel
  obtain ⟨j,k⟩ := preserves_of_adj (biclique_simple _) φ h
  exact .sub k

theorem k4_forbidden : (Grid.graph Grid.k5E).MinorOf Kfour.apex := by
  have p : Kfour.apex.Complete := by
    refine ⟨apex_simple Grid.k4_complete.1,?_⟩
    unfold Adj
    decide +kernel
  exact (contains_complete_five p (by decide)).minor

theorem fig320 : Kfour.Nonouterplanar ∧ KtwoThree.Nonouterplanar :=
  ⟨fun p => p.apex.no_wagner.1 k4_forbidden,fun p => p.apex.no_wagner.2 k23_forbidden⟩

def avoidSide : (Fin 3 ⊕ Fin 3) → (Fin 2 ⊕ Fin 3) ↪ (Fin 3 ⊕ Fin 3)
  | .inl i => Function.Embedding.sumMap i.succAboveEmb (Function.Embedding.refl _)
  | .inr i => (Function.Embedding.sumMap i.succAboveEmb
      (Function.Embedding.refl _)).trans (Equiv.sumComm _ _).toEmbedding

theorem avoid23 : ∀ v, (∀ i, avoidSide v i ≠ v) ∧
    ∀ i j, KtwoThree.Adj i j → (biclique (Fin 3)).Adj (avoidSide v i) (avoidSide v j) := by
  unfold Adj
  decide +kernel

variable {V E : Type*} {G : UGraph V E}

def NoOuterMinor (G : UGraph V E) :=
  ¬ G.ContainsMinor Kfour ∧ ¬ G.ContainsMinor KtwoThree

def NoOuterSubdivision (G : UGraph V E) :=
  ¬ G.ContainsSubdivision Kfour ∧ ¬ G.ContainsSubdivision KtwoThree

def ChartrandHarary (G : UGraph V E) := G.Outerplanar ↔ G.NoOuterSubdivision

theorem NoOuterMinor.no_subdivision (n : G.NoOuterMinor) : G.NoOuterSubdivision :=
  ⟨fun h => n.1 h.minor,fun h => n.2 h.minor⟩

variable [Finite V]

theorem no_outer_minor_iff (G : UGraph V E) : G.NoOuterMinor ↔ G.apex.NoWagner := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨fun h => a (MinorOf.omit_apex h Grid.k4_complete.1 ?_),
      fun h => b (MinorOf.omit_apex h k23_simple (fun v => ⟨_,avoid23 v⟩))⟩
    exact fun v => ⟨v.succAboveEmb,v.succAbove_ne,fun x y i => Grid.k5_complete.2 _ _
      (v.succAboveEmb.injective.ne (distinct_adj Grid.k4_complete.1 i))⟩
  rintro ⟨a,b⟩
  exact ⟨fun h => a (k4_forbidden.trans (MinorOf.apex h Grid.k4_complete.1)),
    fun h => b (k23_forbidden.trans (MinorOf.apex h k23_simple))⟩

theorem Outerplanar.no_outer_minor [Finite E] (p : G.Outerplanar) : G.NoOuterMinor :=
  (no_outer_minor_iff G).mpr p.apex.no_wagner

theorem Outerplanar.no_subdivision [Finite E] (p : G.Outerplanar) : G.NoOuterSubdivision :=
  p.no_outer_minor.no_subdivision

theorem outer_minor_of_wagner [Finite E] (h : G.apex.Wagner) :
    G.Outerplanar ↔ G.NoOuterMinor :=
  (outer_iff_apex G).trans (h.trans (no_outer_minor_iff G).symm)

end Xu.UGraph
