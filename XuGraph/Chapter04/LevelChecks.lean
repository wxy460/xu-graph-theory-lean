import XuGraph.Chapter04.LevelEnergy

namespace Xu.Tiling.LevelSearch
open Finset

def height (z : List ℤ) (i : ℕ) := z[i]?.getD 0

def difference (z : List ℤ) (e : Arc) := height z e.2 - height z e.1

def balance (z : List ℤ) (i : ℕ) (e : Arc) :=
  (if e.1 = i then difference z e else 0) - (if e.2 = i then difference z e else 0)

def check (n : ℕ) (t : List Arc) (z : List ℤ) : Bool :=
  height z n != height z 0 &&
  ((List.range n).all fun i => i == 0 || (t.map (balance z i)).sum == 0) &&
  t.any fun e => t.any fun f => e != f && difference z e == difference z f

def batch (n : ℕ) : List (List Arc) → List (List ℤ) → Bool
  | [], [] => true
  | t::ts, z::zs => check n t z && batch n ts zs
  | _,_ => false

theorem get_test {n} {z : List (List ℤ)} {l : List (List Arc)} (b : batch n l z)
    {t} (m : t ∈ l) : ∃ q, check n t q := by
  induction l generalizing z with
  | nil => simp at m
  | cons u l ih =>
    cases z with
    | nil => simp [batch] at b
    | cons a z =>
      rw [batch,Bool.and_eq_true] at b
      rcases List.mem_cons.mp m with rfl|s
      · exact ⟨a,b.1⟩
      exact ih b.2 s

theorem repeated {n} {t : List Arc} {z : List ℤ} (m : check n t z) (k : t.Nodup)
    (c : Plausible n t.toFinset) {p} (h : Harmonic n t.toFinset p) :
    ¬Set.InjOn (gap p) ↑t.toFinset := by
  simp only [check,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,Bool.or_eq_true,
    beq_iff_eq,List.any_eq_true,List.mem_range] at m
  obtain ⟨⟨d,u⟩,e,a,f,b,i,j⟩ := m
  let q (v) := (height z v : ℝ)
  have gs (w) : gap q w = (difference z w : ℝ) := by simp [gap,difference,q]
  have test : Harmonic n t.toFinset q := by
    intro v r s
    have o := (u v s).resolve_left (Ne.symm r.ne)
    rw [← List.sum_toFinset _ k] at o
    have eq := congrArg (Int.cast (R := ℝ)) o
    rw [Int.cast_sum,Int.cast_zero] at eq
    rw [← eq]
    apply sum_congr rfl
    intro w _
    simp [term,gs,balance]
  have da : q n ≠ q 0 := by simpa [q] using d
  have l := List.mem_toFinset.mpr a
  have r := List.mem_toFinset.mpr b
  exact fun t => i (t l r (h.transfer test c da l r (by rw [gs,gs,j])))

def potentials3 : List (List ℤ) := [
  [0,1,1,2],
  [0,1,1,2]]

def potentials4 : List (List ℤ) := [
  [0,2,3,3,4],
  [0,4,5,5,6],
  [0,1,1,2,4],
  [0,3,4,5,8],
  [0,4,4,5,7],
  [0,4,3,5,8],
  [0,4,4,5,7],
  [0,3,5,4,8],
  [0,4,5,4,7],
  [0,4,5,4,7],
  [0,1,1,2,6],
  [0,2,3,3,7],
  [0,2,3,3,7],
  [0,3,2,3,7],
  [0,1,1,1,2],
  [0,1,1,1,2],
  [0,3,2,3,7],
  [0,1,1,1,2],
  [0,2,3,3,4],
  [0,4,5,5,6],
  [0,1,1,2,4],
  [0,3,4,5,8],
  [0,4,4,5,7],
  [0,4,3,5,8],
  [0,3,5,4,8],
  [0,4,5,4,7],
  [0,1,1,2,6],
  [0,2,3,3,7],
  [0,3,2,3,7]]

def potentials5 : List (List ℤ) := [
  [0,2,3,3,4,6],
  [0,7,10,11,12,15],
  [0,8,12,12,13,15],
  [0,7,11,10,12,15],
  [0,7,10,12,11,15],
  [0,8,12,13,12,15],
  [0,4,5,5,6,10],
  [0,8,10,11,11,15],
  [0,8,11,10,11,15],
  [0,6,8,9,9,10],
  [0,6,7,7,8,10],
  [0,1,1,2,2,3],
  [0,3,4,5,8,15],
  [0,1,1,2,2,3],
  [0,4,4,5,7,15],
  [0,2,2,3,3,5],
  [0,3,4,4,5,8],
  [0,4,3,5,8,15],
  [0,4,3,4,5,8],
  [0,3,5,4,8,15],
  [0,1,2,1,2,3],
  [0,4,5,4,7,15],
  [0,3,4,4,5,8],
  [0,2,3,2,3,5],
  [0,4,4,3,5,8],
  [0,2,3,3,7,15],
  [0,3,2,3,7,15],
  [0,2,3,3,4,10],
  [0,3,4,5,4,8],
  [0,3,5,4,4,8],
  [0,1,1,2,4,10],
  [0,2,3,3,4,6]]

def values : ℕ → List (List ℤ)
  | 3 => potentials3
  | 4 => potentials4
  | 5 => potentials5
  | _ => []

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem checked (n : ℕ) (l : 2 ≤ n) (r : n ≤ 5) :
    batch n (casesAt n) (values n) := by
  rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl|rfl|rfl|rfl <;>
    decide +kernel

theorem impossible {n} (l : 2 ≤ n) (r : n ≤ 5) {A} (c : Plausible n A)
    {p} (h : Harmonic n A p) : ¬Set.InjOn (gap p) ↑A := by
  obtain ⟨t,m,k,rfl⟩ := complete c
  obtain ⟨z,u⟩ := get_test (checked n l r) m
  exact repeated u k c h

end Xu.Tiling.LevelSearch
