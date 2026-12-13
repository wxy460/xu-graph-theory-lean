import XuGraph.Chapter05.Ports

namespace Xu.Domino
open Finset
abbrev Cell := ℕ × ℕ
abbrev Tile := Cell × Cell

def cells (t : Tile) : Finset Cell := {t.1,t.2}
def parity (p : Cell) := (p.1+p.2)%2
def adjacent (a b : Cell) : Prop :=
  (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1))

instance (a b : Cell) : Decidable (adjacent a b) := by unfold adjacent; infer_instance

def Packing (A : Finset Cell) (P : Finset Tile) :=
  ∀ t ∈ P, adjacent t.1 t.2 ∧ cells t ⊆ A ∧ ∀ u ∈ P, t ≠ u → Disjoint (cells t) (cells u)

instance (A : Finset Cell) (P : Finset Tile) : Decidable (Packing A P) := by
  unfold Packing
  infer_instance

def Tileable (A : Finset Cell) := ∃ P, Packing A P ∧ P.biUnion cells = A

theorem opposite {a b} (h : adjacent a b) : parity a + parity b = 1 := by
  unfold adjacent at h
  unfold parity
  omega

theorem one {t : Tile} (h : adjacent t.1 t.2) (i : ℕ) (u : i ≤ 1) :
    ((cells t).filter (fun p => parity p = i)).card = 1 := by
  have r := opposite h
  rcases show (parity t.1 = i ∧ parity t.2 ≠ i) ∨ (parity t.1 ≠ i ∧ parity t.2 = i)
      by omega with ⟨a,b⟩|⟨a,b⟩ <;> simp [cells,filter_insert,filter_singleton,a,b]

variable {A : Finset Cell} {P : Finset Tile}

theorem count (h : Packing A P) (i : ℕ) (u : i ≤ 1) :
    ((P.biUnion cells).filter (fun p => parity p = i)).card = P.card := by
  have d : (P : Set Tile).PairwiseDisjoint cells := fun _ a _ b n => (h _ a).2.2 _ b n
  rw [filter_biUnion,card_biUnion (d.mono_on fun _ _ => filter_subset _ _)]
  rw [sum_congr rfl (fun t a => one (h t a).1 i u)]
  simp

theorem balanced (a : Tileable A) :
    (A.filter (fun p => parity p = 0)).card = (A.filter (fun p => parity p = 1)).card := by
  obtain ⟨P,h,f⟩ := a
  rw [← f,count h 0 (by decide),count h 1 (by decide)]

theorem bound (h : Packing A P) (i : ℕ) (u : i ≤ 1) :
    P.card ≤ (A.filter (fun p => parity p = i)).card := by
  rw [← count h i u]
  apply card_le_card
  apply filter_subset_filter
  exact biUnion_subset.mpr fun t a => (h t a).2.1

def board (n : ℕ) (b : Bool) :=
  (((range n ×ˢ range n).erase (0, if b then n-1 else 0)).erase
    (n-1,if b then 0 else n-1))

def horizontal (n : ℕ) (b : Bool) : Finset Tile :=
  ((range n ×ˢ range (n/2)).image fun (x,y) => ((x,2*y),(x,2*y+1))).filter
    fun t => cells t ⊆ board n b

theorem colors_four :
    ((board 4 false).filter (fun p => parity p = 0)).card = 6 ∧
    ((board 4 false).filter (fun p => parity p = 1)).card = 8 := by decide +kernel

theorem colors_eight (b : Bool) :
    ((board 8 b).filter (fun p => parity p = b.toNat)).card = 30 ∧
    ((board 8 b).filter (fun p => parity p = (!b).toNat)).card = 32 := by
  cases b <;> decide +kernel

theorem figure58 : ¬ Tileable (board 4 false) := by
  intro h
  have := balanced h
  rw [colors_four.1,colors_four.2] at this
  contradiction

theorem chess (b : Bool) : ¬ Tileable (board 8 b) := by
  intro h
  have t := balanced h
  obtain ⟨a,c⟩ := colors_eight b
  apply (show (30 : ℕ) ≠ 32 from by decide)
  exact a.symm.trans ((show ((board 8 b).filter (fun p => parity p = b.toNat)).card =
    ((board 8 b).filter (fun p => parity p = (!b).toNat)).card by
      cases b
      · exact t
      exact t.symm).trans c)

set_option maxHeartbeats 1500000 in
theorem sharp_four : Packing (board 4 false) (horizontal 4 false) ∧
    (horizontal 4 false).card = 6 ∧ ∀ T, Packing (board 4 false) T → T.card ≤ 6 := by
  exact ⟨by decide +kernel,by decide +kernel,fun _ h => (bound h 0 (by decide)).trans_eq colors_four.1⟩

set_option maxHeartbeats 3000000 in
theorem sharp_eight (b : Bool) : Packing (board 8 b) (horizontal 8 b) ∧
    (horizontal 8 b).card = 30 ∧ ∀ T, Packing (board 8 b) T → T.card ≤ 30 := by
  refine ⟨?_,?_,fun _ h => (bound h b.toNat (by cases b <;> decide)).trans_eq (colors_eight b).1⟩ <;>
    cases b <;> decide +kernel

end Xu.Domino
