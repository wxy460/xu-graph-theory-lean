import XuGraph.Chapter04.LevelSolutions

namespace Xu.Tiling.LevelSearch
def readings (n : ℕ) (codes : List ℕ) : List (List ℤ) :=
  codes.map fun v => (List.range (n+1)).map fun i => ((v / 1000^(n-i) % 1000 : ℕ) : ℤ)

def choices (m n r i : ℕ) (t : List Arc) :=
  let u := (t.filter fun e => e.2 == i).length
  let e := t.length
  let v := (t.filter fun f => decide (f.2 ≤ i)).length
  let a := if i == 0 then r else max (3-u) 1
  let b := min (m-(e+n-(i+1))) (2*m-(e+v+3*(n-(i+1))+r))
  if (i != 0 && u == 0) || decide (b < a) then []
  else ((row n i).sublists.filter (fun l => decide (a ≤ l.length ∧ l.length ≤ b))).map (t ++ ·)

def completeRows (m n r : ℕ) : ℕ → ℕ → List Arc → List (List Arc)
  | _, 0, t => if t.length == m && decide (r ≤ (t.filter fun e => e.2 == n).length)
      then [t] else []
  | i, k+1, t => (choices m n r i t).flatMap (completeRows m n r (i+1) k)

variable {m n r i k : ℕ} {a t : List Arc} {keep : Bands → Bool}

theorem choices_include (l : a ∈ (row n i).sublists) (p : allowed m n r i t a)
    (q : t.length + a.length + (n - (i+1)) ≤ m) : t ++ a ∈ choices m n r i t := by
  simp only [allowed,decide_eq_true_eq] at p
  simp only [choices,beq_iff_eq,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq]
  split <;> split
  · omega
  · exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨l,by rw [decide_eq_true_eq];omega⟩,rfl⟩
  · omega
  · exact List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨l,by rw [decide_eq_true_eq];omega⟩,rfl⟩

def endsWell (m n r : ℕ) (t : List Arc) :=
  t.length == m && decide (r ≤ (t.filter fun e => e.2 == n).length)

theorem rows_from (positive : 0 < r) (eq : i+k = n) (p : t ∈ build m n r n) (q : endsWell m n r t) :
    ∃ b ∈ build m n r i, t ∈ completeRows m n r i k b ∧ b.length + k ≤ m := by
  induction k generalizing i with
  | zero =>
    rw [Nat.add_zero] at eq
    subst i
    simp only [endsWell,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at q
    exact ⟨t,p,by simp [completeRows,q.1,q.2],by omega⟩
  | succ k ih =>
    obtain ⟨u,s,h,w⟩ := ih (show (i+1)+k = n by omega)
    rw [build] at s
    obtain ⟨b,sb,v⟩ := List.mem_flatMap.mp s
    obtain ⟨a,l,rfl⟩ := List.mem_map.mp v
    obtain ⟨l,c⟩ := List.mem_filter.mp l
    rw [List.length_append] at w
    have e := choices_include l c (by omega)
    refine ⟨b,sb,by rw [completeRows];exact List.mem_flatMap.mpr ⟨_,e,h⟩,?_⟩
    simp only [allowed,decide_eq_true_eq] at c
    omega

def sections (m n r i j : ℕ) :=
  (build m n r i).drop j

def solvedAfter (keep : Bands → Bool) (m n r i j : ℕ) :=
  ∀ b ∈ sections m n r i j, ∀ t ∈ completeRows m n r i (n-i) b, ∃ z, verified keep n t z

def block (m n r i j h : ℕ) :=
  ((sections m n r i j).take h).flatMap (completeRows m n r i (n-i))

theorem join_section {j h : ℕ} {zs : List (List ℤ)}
    (a : identified keep n (block m n r i j h) zs) (c : solvedAfter keep m n r i (j+h)) :
    solvedAfter keep m n r i j := by
  intro b v t w
  rw [← List.take_append_drop h (sections m n r i j),List.mem_append] at v
  rcases v with v|v
  · exact has_values a (List.mem_flatMap.mpr ⟨b,v,w⟩)
  unfold sections at v
  rw [List.drop_drop] at v
  exact c b v t w

theorem no_sections {j : ℕ} (h : (sections m n r i j).isEmpty) :
    solvedAfter keep m n r i j := by
  intro b hb
  rw [List.isEmpty_iff.mp h] at hb
  contradiction

theorem checked_sections (p : 0 < r) (u : i ≤ n)
    (q : solvedAfter keep m n r i 0) : AllFound keep m n r := by
  intro t w
  obtain ⟨a,b⟩ := List.mem_filter.mp w
  obtain ⟨s,l,e,_⟩ := rows_from p (Nat.add_sub_of_le u) a b
  exact q s (by simpa only [sections,List.drop_zero] using l) t e

end Xu.Tiling.LevelSearch
