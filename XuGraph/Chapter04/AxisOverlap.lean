import XuGraph.Chapter04.AxisRooted

namespace Xu.Tiling.LevelSearch.AxisIndex
open Finset Squared
variable {m n k q : ℕ} {I : Index} {R : Squared (Fin n)} {T : Template n}

def coversCell (t : Piece) (x y : ℕ) :=
  decide (t.x ≤ x ∧ x < t.x+t.s ∧ t.y ≤ y ∧ y < t.y+t.s)

theorem inside_cell {t : Piece} {x y : ℕ} (h : coversCell t x y) :
    t.tile.Inside x y := by
  simp only [coversCell,decide_eq_true_eq] at h
  simp only [Piece.tile,Tile.Inside,Tile.right,Tile.bottom]
  exact_mod_cast h

def overlap (T : Template n) (i j : Fin n) (x y : ℕ) :=
  i != j && coversCell (T.piece i) x y && coversCell (T.piece j) x y

theorem no_overlap {i j : Fin n} {x y : ℕ} (h : overlap T i j x y) (p : Represents T R) :
    False := by
  obtain ⟨V,_,a,b,c,d,e⟩ := p
  simp only [overlap,Bool.and_eq_true,bne_iff_ne] at h
  exact h.1.1 (e.tiles.disjoint (mem_univ i) (mem_univ j) (inside_cell h.1.2) (inside_cell h.2))

def Skipped (I : Index) (n : ℕ) (bad : Finset (Fin q)) :=
  ∀ j ∈ bad, ∀ R : Squared (Fin n), ¬ Represents (row n (I.codes j)) R

theorem cover_good {bad : Finset (Fin q)}
    (l : 3 ≤ n) (h : Oriented I n m) (t : Cleared I n q m) (w : Skipped I n bad)
    (p : R.Perfect) (s : R.Simple) :
    ∃ i : ↥(badᶜ), Represents (row n (I.codes i.val)) R := by
  obtain ⟨i,v⟩ := covers_front l h t p s
  exact ⟨⟨i,mem_compl.mpr fun g => w i g R v⟩,v⟩

theorem nonoverlap_count {bad : Finset (Fin q)}
    (l : 3 ≤ n) (h : Oriented I n m) (t : Cleared I n q m) (w : Skipped I n bad)
    (size : q - #bad = k) (b : Frame.AtLeast n k) :
    Squared.Count n k (fun R => R.Perfect ∧ R.Simple) := by
  obtain ⟨f,g,v⟩ := b
  choose j hj using fun i => cover_good l h t w (g i).1 (g i).2.1
  have ij : Function.Injective j := by
    intro x y z
    apply v
    have a := hj x
    rw [z] at a
    exact Represents.agree a (hj y)
  have card : Fintype.card (Fin k) = Fintype.card ↥(badᶜ) := by
    rw [Fintype.card_fin,Fintype.card_coe,card_compl,Fintype.card_fin,size]
  refine ⟨f,fun i => ⟨(g i).1,(g i).2.1⟩,v,?_⟩
  rintro R ⟨p,s⟩
  obtain ⟨i,u⟩ := cover_good l h t w p s
  obtain ⟨y,rfl⟩ := ((Fintype.bijective_iff_injective_and_card j).mpr ⟨ij,card⟩).2 i
  exact ⟨y,Represents.agree u (hj y)⟩

end Xu.Tiling.LevelSearch.AxisIndex
