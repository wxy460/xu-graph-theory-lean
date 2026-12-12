import XuGraph.Chapter02.TreeExchange
import XuGraph.Chapter01.Spanning

namespace Xu.UGraph
open Finset

variable {V E : Type*} (G : UGraph V E) {n k : ℕ} (p : V → Fin n)

def acrossParts (F : Finset E) := F.filter fun e => mono p (G.ends e) = 0

def collapseParts (F : Finset E) : UGraph (Fin n) (G.acrossParts p F) :=
  ⟨G.vertices.map p,fun e => (G.ends e.val).map p⟩

theorem collapse_connected (onto : Function.Surjective p) {F : Finset E}
    (c : (G.onEdges F).Connected) : (G.collapseParts p F).Connected := by
  apply (G.collapseParts p F).connected_iff_cut.mpr
  rintro S ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨a,rfl⟩ := onto i
  obtain ⟨b,rfl⟩ := onto j
  obtain ⟨e,x,hx,y,hy,r⟩ := (G.onEdges F).connected_iff_cut.mp c (p ⁻¹' S) ⟨a,hi⟩ ⟨b,hj⟩
  have ne : p x ≠ p y := fun eq => hy (show p y ∈ S from eq ▸ (show p x ∈ S from hx))
  change G.ends e.val = s(x,y) at r
  have m : e.val ∈ G.acrossParts p F := mem_filter.mpr ⟨e.property,by simp [r,mono,ne]⟩
  refine ⟨⟨_,m⟩,p x,hx,p y,hy,?_⟩
  exact congrArg (Sym2.map p) r

theorem connected_across (onto : Function.Surjective p) {F : Finset E}
    (c : (G.onEdges F).Connected) : n-1 ≤ (G.acrossParts p F).card := by
  let H := G.collapseParts p F
  have h := H.component_lower
  rw [H.connected_iff_one.mp (G.collapse_connected p onto c),order,size,Fintype.card_fin,
    Fintype.card_coe] at h
  omega

theorem packing_bound [Fintype E] (onto : Function.Surjective p) (T : Fin k → Finset E)
    (trees : ∀ i, G.SpanningTree (T i))
    (dis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    k * (n-1) ≤ (G.acrossParts p univ).card := by
  classical
  let C := fun i => G.acrossParts p (T i)
  have low : ∑ _i : Fin k, (n-1) ≤ ∑ i, (C i).card :=
    sum_le_sum fun i _ => G.connected_across p onto (trees i).1
  have sub : univ.biUnion C ⊆ G.acrossParts p univ := by
    intro e m
    obtain ⟨i,_,u⟩ := mem_biUnion.mp m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩
  have pair : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint C := by
    intro i _ j _ ne
    exact (dis i j ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← card_biUnion pair] at low
  exact low.trans (card_le_card sub)

end Xu.UGraph
