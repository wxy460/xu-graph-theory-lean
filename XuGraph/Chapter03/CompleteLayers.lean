import XuGraph.Chapter03.Thickness
import XuGraph.Chapter03.Octahedron

namespace Xu.Grid
open UGraph
set_option maxHeartbeats 2000000

def extendE (A : Fin 14 → Fin 8 × Fin 8) (e : Fin 14) : Fin 10 × Fin 10 :=
  ((A e).1.castSucc.castSucc,(A e).2.castSucc.castSucc)

def extendP (P : Fin 8 → Point) (x : Fin 10) : Point :=
  if h : x.val < 8 then P ⟨x.val,h⟩ else if x.val = 8 then (-69,65) else (66,68)

theorem extendedFirst : test (extendE primalE) (extendP primalP) := by decide +kernel
theorem extendedSecond : test (extendE otherLayerE) (extendP otherLayerP) := by decide +kernel

abbrev Sheet (n : ℕ) := Σ m : ℕ, UGraph (Fin n) (Fin m)
def sheets8 : Fin 2 → Sheet 8 :=
  ![⟨14,graph primalE⟩,⟨14,graph otherLayerE⟩]
def sheets10 : Fin 3 → Sheet 10 :=
  ![⟨14,graph (extendE primalE)⟩,⟨14,graph (extendE otherLayerE)⟩,⟨17,graph fanE⟩]

def Partition {n k : ℕ} (L : Fin k → Sheet n) :=
  (∀ i, (L i).2.Simple ∧ (L i).2.StraightPlanar) ∧
  ∀ x y : Fin n, x ≠ y → ∃! i, (L i).2.Adj x y

theorem eight : Partition sheets8 := by
  constructor
  · intro i
    fin_cases i
    · exact primalPlanar
    exact otherLayerPlanar
  unfold Adj ExistsUnique
  decide +kernel

theorem ten : Partition sheets10 := by
  constructor
  · intro i
    fin_cases i
    · exact ⟨simple extendedFirst,straight extendedFirst⟩
    · exact ⟨simple extendedSecond,straight extendedSecond⟩
    exact fanPlanar
  unfold Adj ExistsUnique
  decide +kernel

variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E]

theorem layers_of_partition {n k : ℕ} {L : Fin k → Sheet n} (t : Partition L) (pos : 0 < k)
    (s : G.Simple) (ord : G.order ≤ n) : G.PlanarLayers k := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card V ≤ Fintype.card (Fin n) by rwa [Fintype.card_fin])
  have u (e : E) : ∃ i a, ((G.ends e).map j) = (L i).2.ends a := by
    obtain ⟨⟨x,y⟩,h⟩ := Sym2.mk_surjective (G.ends e)
    change s(x,y) = G.ends e at h
    obtain ⟨i,⟨a,v⟩,_⟩ := t.2 (j x) (j y) (j.injective.ne (distinct_adj s ⟨e,h.symm⟩))
    exact ⟨i,a,by rw [← h,Sym2.map_mk,v]⟩
  choose c b using u
  refine ⟨pos,c,fun i => (t.1 i).2.planar.of_adj (simple_on s _) j ?_⟩
  rintro x y ⟨e,h⟩
  have l := b e.val
  change G.ends e.val = s(x,y) at h
  have r : c e.val = i := (Finset.mem_filter.mp e.property).2
  rw [r,h,Sym2.map_mk] at l
  exact l.imp fun a p => p.symm

theorem nine_ten (s : G.Simple) (ord : G.order = 9 ∨ G.order = 10) : G.PlanarLayers 3 :=
  layers_of_partition ten (by decide) s (by omega)

theorem small_complete (h : G.Complete) (n : 3 ≤ G.order) (u : G.order ≤ 8) :
    G.thickness = (G.order*(G.order-1)) ⌈/⌉ (6*G.order-12) ∧
    G.thickness = (G.order+7)/6 := by
  rw [complete_rounding n,and_self]
  refine le_antisymm ?_ (complete_thickness_floor h n)
  rcases le_or_gt G.order 4 with l|l
  · rw [(thickness_one G).mpr (straight_four h.1 l).planar];omega
  have a := (layers_of_partition eight (by decide) h.1 u).le
  omega
end Xu.Grid
