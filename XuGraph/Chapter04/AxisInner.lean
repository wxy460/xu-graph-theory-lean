import XuGraph.Chapter04.AxisBound

namespace Xu.Tiling.LevelSearch.AxisIndex
open Reduced
variable {n q a b m : ℕ} {I : Index}

def innerBox (T : Template n) (i j u v : Fin n) : Bool :=
  let P := T.piece
  decide (i ≠ j ∧ (P i).r ≤ (P j).r ∧ (P i).b ≤ (P j).b ∧
    (P i).x ≤ (P j).x ∧ (P i).y ≤ (P j).y ∧
    ((P u).x = (P i).x ∧ (P u).b = (P j).b) ∧
    ((P v).r = (P j).r ∧ (P v).y = (P i).y) ∧
    (∀ s, ((P s).x < (P j).r ∧ (P i).x < (P s).r ∧ (P s).y < (P j).b ∧ (P i).y < (P s).b) →
      (P i).x ≤ (P s).x ∧ (P s).r ≤ (P j).r ∧ (P i).y ≤ (P s).y ∧ (P s).b ≤ (P j).b) ∧
    ¬ ((P i).x = 0 ∧ (P i).y = 0 ∧ (P j).r = T.width ∧ (P j).b = T.height))

theorem inner_forbidden {T : Template n} {i j u v : Fin n} (p : innerBox T i j u v) :
    ¬ GridBoxes T.piece T.width T.height := by
  simp only [innerBox,decide_eq_true_eq] at p
  obtain ⟨d,r,f,x,y,g,h,t,z⟩ := p
  exact fun k => z (k i j d r f x y ⟨u,g⟩ ⟨v,h⟩ t)

def encodedBox (n c t : ℕ) :=
  let i := t &&& 31
  let j := (t >>> 5) &&& 31
  let u := (t >>> 10) &&& 31
  let v := (t >>> 15) &&& 31
  if h : i < n ∧ j < n ∧ u < n ∧ v < n then
    innerBox (row n c) ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨u,h.2.2.1⟩ ⟨v,h.2.2.2⟩
  else false

def allInside (I : Index) (n a b q : ℕ) :=
  (List.range (b-a)).all fun k => encodedBox n (I.codes (a+k)) (q >>> (20*k))

theorem clear_inside (q : ℕ) (p : allInside I n a b q) : Cleared I n a b := by
  intro i l h
  simp only [allInside,List.all_eq_true,List.mem_range] at p
  have e := p (i-a) (by omega)
  rw [Nat.add_sub_of_le l] at e
  unfold encodedBox at e
  dsimp only at e
  split at e
  · exact inner_forbidden e
  contradiction

theorem cleared_combine (m : ℕ) (p : Cleared I n a m) (h : Cleared I n m b) :
    Cleared I n a b := by
  intro i l r
  rcases lt_or_ge i m with v | v
  · exact p i l v
  exact h i v r

end Xu.Tiling.LevelSearch.AxisIndex
