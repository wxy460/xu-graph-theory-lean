import XuGraph.Chapter04.LevelBoundary
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

namespace Xu.Tiling.LevelSearch.Reduced
open Finset

abbrev Group := ℕ × ℕ
abbrev Cell := ℕ × Finset ℕ

def seg (d u : ℕ) : List Group :=
  if u == 0 then [] else [(d,u)]

def divide (n : ℕ) : ℕ → ℕ → List Group → List (List ℕ × List Group)
  | _,k,[] => if k == 0 then [([],[])] else []
  | i,k,(d,s)::gs =>
    if decide (n < d) then []
    else
      (List.range (min s k + 1)).flatMap fun u =>
        if (d == 0 && u != 0) || (d == n && u != s) then []
        else (divide n (i+s) (k-u) gs).map fun t =>
          (List.range' i u ++ t.1, seg (d-1) u ++ seg d (s-u) ++ t.2)

def fill : ℕ → ℕ → List Group → List (List Arc)
  | 0,_,_ => [[]]
  | _+1,_,[] => []
  | n+1,i,(d,s)::gs =>
    (divide n (i+1) d (seg d (s-1) ++ gs)).flatMap fun t =>
      (fill n (i+1) t.2).map fun rest => (t.1.map (i,·)) ++ rest

def extend (n a b : ℕ) (gs : List Group) :=
  (divide (n+1) 2 a gs).flatMap fun t =>
    (fill (n+1) 1 ((b,1)::t.2)).map fun rest => (t.1.map (0,·)) ++ rest

def block (d : ℕ) (xs : Finset ℕ) : List Cell :=
  if xs = ∅ then [] else [(d,xs)]

def shape (l : List Cell) : List Group := l.map fun g => (g.1,#g.2)

def pool : List Cell → Finset ℕ
  | [] => ∅
  | (_,s)::gs => s ∪ pool gs

def arranged (p : ℕ → ℕ) : ℕ → List Cell → Prop
  | _,[] => True
  | i,(_,s)::gs => s.image p = Ico i (i+#s) ∧ arranged p (i+#s) gs

def separate : List Cell → Prop
  | [] => True
  | (_,s)::gs => s.Nonempty ∧ Disjoint s (pool gs) ∧ separate gs

variable {d s u n i : ℕ} {a b : Finset ℕ} {gs hs : List Cell} {p q : ℕ → ℕ}

@[simp] theorem pool_append (gs hs : List Cell) : pool (gs ++ hs) = pool gs ∪ pool hs := by
  induction gs with
  | nil => simp [pool]
  | cons g gs ih => simp only [List.cons_append,pool,ih,union_assoc]

@[simp] theorem pool_block (d) (a : Finset ℕ) : pool (block d a) = a := by
  unfold block
  split <;> simp_all [pool]

@[simp] theorem shape_append (gs hs : List Cell) : shape (gs ++ hs) = shape gs ++ shape hs := by
  simp [shape]

@[simp] theorem shape_block (d) (a : Finset ℕ) : shape (block d a) = seg d #a := by
  simp only [seg,beq_iff_eq,card_eq_zero,block]
  split <;> rfl

theorem add_block : separate (block d a ++ gs) ↔ Disjoint a (pool gs) ∧ separate gs := by
  unfold block
  split
  · subst a; simp
  · simp [separate,nonempty_iff_ne_empty.mpr (by assumption)]

theorem arrange_block :
    arranged p i (block d a ++ gs) ↔ a.image p = Ico i (i+#a) ∧ arranged p (i+#a) gs := by
  unfold block
  split
  · subst a; simp
  · simp [arranged]

theorem arranged.eqOn (h : arranged p i gs) (k : ∀ x ∈ pool gs, p x = q x) :
    arranged q i gs := by
  induction gs generalizing i with
  | nil => trivial
  | cons g gs ih =>
    rw [pool] at k
    rw [arranged] at h ⊢
    exact ⟨(image_congr (fun x u => (k x (mem_union_left _ u)).symm)).trans h.1,
      ih h.2 (fun x u => k x (mem_union_right _ u))⟩

theorem mergeRanks (k : #a + #b = n) (u : a.image p = Ico i (i+#a))
    (v : b.image p = Ico (i+#a) (i+#a+#b)) : (a ∪ b).image p = Ico i (i+n) := by
  rw [image_union,u,v]
  ext x
  simp only [mem_union,mem_Ico]
  omega

theorem completeImage (h : arranged p i gs) (s : separate gs) :
    (pool gs).image p = Ico i (i+#(pool gs)) := by
  induction gs generalizing i with
  | nil => simp [pool]
  | cons g gs ih =>
    rw [separate] at s
    rw [arranged] at h
    rw [pool]
    exact mergeRanks (card_union_of_disjoint s.2.1).symm h.1 (ih h.2 s.2.2)

end Xu.Tiling.LevelSearch.Reduced
