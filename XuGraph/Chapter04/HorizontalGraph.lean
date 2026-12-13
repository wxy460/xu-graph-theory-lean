import XuGraph.Chapter04.GridBranches
import XuGraph.Chapter04.UncutRectangle
import XuGraph.Chapter04.TileSeparators

namespace Xu.Tiling.Squared
open Finset
variable {E V : Type*} [Fintype E] {R : Squared E}

theorem Wiring.four [Fintype V] (L : R.Wiring V) (h : R.Simple) (n : 3 ≤ R.order) :
    4 ≤ L.augmented.order := by
  classical
  have middle (i) : ∃ v, 0 < L.y v ∧ L.y v < R.height ∧
      (L.y v = (R.tile i).top ∨ L.y v = (R.tile i).bottom) := by
    obtain ⟨p,_,_,a,b⟩ := R.tiling.fits i (mem_univ _)
    have l : (R.tile i).top < (R.tile i).bottom := lt_add_of_pos_right _ p
    rcases R.not_full h n i with k|k
    · exact ⟨_,k.trans_le (L.y_tail i).ge,(L.y_tail i).trans_lt (l.trans_le b),.inl (L.y_tail i)⟩
    exact ⟨_,(a.trans_lt l).trans_le (L.y_head i).ge,(L.y_head i).trans_lt k,.inr (L.y_head i)⟩
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) R.count)
  obtain ⟨u,a,b,_⟩ := middle i
  obtain ⟨j,p,q⟩ := R.crosses h n a b
  obtain ⟨v,c,d,e⟩ := middle j
  have k : u ≠ v := fun t => e.elim (fun z => p.ne (z.symm.trans (congrArg L.y t.symm)))
    (fun z => q.ne ((congrArg L.y t).trans z))
  have st := L.distinct
  have s (w : V) (m : 0 < L.y w) : L.source ≠ w :=
    fun t => m.ne ((congrArg L.y t.symm).trans L.y_source).symm
  have t (w : V) (m : L.y w < R.height) : L.sink ≠ w :=
    fun j => m.ne ((congrArg L.y j.symm).trans L.y_sink)
  have sz : ({L.source,L.sink,u,v} : Finset V).card = 4 := by
    simp [st,s u a,s v c,t u b,t v d,k]
  exact sz ▸ (card_le_univ ({L.source,L.sink,u,v} : Finset V))

theorem Wiring.augmented_three [Fintype V] (L : R.Wiring V) (h : R.Simple) (n : 3 ≤ R.order) :
    L.augmented.ThreeConnected := by
  classical
  exact ⟨L.four h n,L.augmented_connected,fun x => by simpa using L.pair_joined h x x,
    L.pair_joined h⟩

open scoped Classical in
theorem horizontal_three (h : R.Simple) (n : 3 ≤ R.order) :
    R.horizontal.augmented.KConnected 3 ∧ R.horizontal.augmented.Planar := by
  classical
  exact ⟨(UGraph.three_connected _).mpr (R.horizontal.augmented_three h n),R.horizontal_planar⟩

end Xu.Tiling.Squared
