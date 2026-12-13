import XuGraph.Chapter06.ColorTable

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}

namespace ColorTable

def width (n : ℕ) := if n % 2 = 0 then n+1 else n

def allPairs (n : ℕ) (x y : Fin n) := (x.val+y.val) % width n + 1

theorem complete_rows (n : ℕ) (l : 2 ≤ n) (u : n ≤ 6) :
    Rows (allPairs n) (width n) ∧ Vertices (allPairs n) := by
  unfold Rows Vertices
  interval_cases n <;> decide +kernel

theorem complete_paint (n : ℕ) (l : 2 ≤ n) (u : n ≤ 6) (G : UGraph (Fin n) E) (h : G.Complete) :
    ∃ v c, G.TotalColoring (width n) v c ∧ (∀ x, (v x).val+1 = allPairs n x x) ∧
    ∀ e x y, G.ends e = s(x,y) → (c e).val+1 = allPairs n x y := by
  obtain ⟨b,v⟩ := complete_rows n l u
  have a : Represents (allPairs n) G :=
    ⟨h.1,fun x y => ⟨fun g => ⟨Loopless.ne (G:=G) h.1.1 g,Nat.succ_pos _⟩,fun g => h.2 x y g.1⟩⟩
  exact ⟨_,_,total b a v,vertex_at b v,fun _ _ _ j => paint_at b a j⟩

def pair33 (x y : Fin 6) :=
  if x = y then if x.val < 3 then 4 else 5
  else if x.val/3 = y.val/3 then 0 else (x.val + y.val)%3+1

def center8 (i : Fin 8) : ℕ := ![2,6,2,3,4,6,0,7] i

def dense8 (x y : Fin 8) : ℕ :=
  if x = y then center8 x + 1
  else if (min x.val y.val = 0 ∧ 2 ≤ max x.val y.val ∧ max x.val y.val ≤ 4) ∨
    (min x.val y.val = 1 ∧ 5 ≤ max x.val y.val) then 0
  else if max x.val y.val = 7 then 2 * min x.val y.val % 7 + 1
  else (x.val+y.val)%7 + 1

theorem pairs_valid : Rows pair33 5 ∧ Vertices pair33 ∧
    ∀ x y : Fin 6, x ≠ y ∧ 0 < pair33 x y ↔ x.val/3 ≠ y.val/3 := by
  unfold Rows Vertices
  decide +kernel

theorem dense_valid : Rows dense8 8 ∧ Vertices dense8 ∧
    ∀ x : Fin 8, ∃ y, y ≠ x ∧ dense8 x y = 0 := by
  unfold Rows Vertices
  decide +kernel

def twoThree (x y : Fin 6) :=
  let i := x.val/2
  let j := y.val/2
  let a := ![5,0,1,4,2,3] x
  let b := ![5,0,1,4,2,3] y
  if i = j then 0 else if a = 5 then b else if b = 5 then a else 3*(a+b)%5

def threeFour (x y : Fin 12) :=
  let i := x.val/3
  let j := y.val/3
  if i = j then 0 else ((i ^^^ j)-1)*3 + (x.val+y.val)%3 + 1

def threeThree : Fin 9 → Fin 9 → ℕ :=
  ![![0,0,0,1,2,3,4,5,6],![0,0,0,5,3,4,1,6,2],![0,0,0,6,4,5,3,7,1],
    ![1,5,6,0,0,0,2,3,4],![2,3,4,0,0,0,7,1,5],![3,4,5,0,0,0,6,2,7],
    ![4,1,3,2,7,6,0,0,0],![5,6,7,3,1,2,0,0,0],![6,2,1,4,5,7,0,0,0]]

def Parts {n : ℕ} (T : Fin n → Fin n → ℕ) (m : ℕ) :=
  ∀ x y, 0 < T x y ↔ x.val/m ≠ y.val/m

theorem two_three_valid : Rows twoThree 4 ∧ Parts twoThree 2 := by
  unfold Rows Parts
  decide +kernel

theorem three_four_valid : Rows threeFour 9 ∧ Parts threeFour 3 := by
  unfold Rows Parts
  decide +kernel

theorem three_three_valid : Rows threeThree 7 ∧ Parts threeThree 3 := by
  unfold Rows Parts
  decide +kernel

end ColorTable

end Xu.UGraph
