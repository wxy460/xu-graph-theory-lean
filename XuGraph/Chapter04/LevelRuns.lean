import XuGraph.Chapter04.LevelBranches

namespace Xu.Tiling.LevelSearch.Quick
variable {n m r i j k h d e c : ℕ} {keep : Bands → Bool}

def confirmed (keep : Bands → Bool) (n : ℕ) : List Board → ℕ → ℕ → Bool
  | [],c,d => c == 0 && d == 0
  | _::_,_,0 => false
  | x::l,c,d+1 => valid keep n x c && confirmed keep n l (c >>> (16*(n+1))) d

theorem confirmed_length {l : List Board} (p : confirmed keep n l c d) :
    tested keep n l c ∧ l.length = d := by
  induction l generalizing c d with
  | nil =>
    rw [confirmed,Bool.and_eq_true,beq_iff_eq (a := d)] at p
    exact ⟨p.1,p.2.symm⟩
  | cons x l ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [confirmed,Bool.and_eq_true] at p
      obtain ⟨a,b⟩ := ih p.2
      rw [tested,Bool.and_eq_true,List.length_cons,b]
      exact ⟨⟨p.1,a⟩,rfl⟩

def total (m n r i j : ℕ) :=
  (sections m n r i j).flatMap (fun t =>
    descend m n r i (n-i) (initial n i t).1 (initial n i t).2)

def Report (keep : Bands → Bool) (m n r i j d : ℕ) :=
  solvedAfter keep m n r i j ∧ (total m n r i j).length = d

theorem advance (l : m ≤ 15) (a : confirmed keep n (collect m n r i j h) c d)
    (b : Report keep m n r i (j+h) e) : Report keep m n r i j (d+e) := by
  have q := confirmed_length a
  refine ⟨section_done l q.1 b.1,?_⟩
  rw [← q.2,← b.2,total,← List.take_append_drop h (sections m n r i j),
    List.flatMap_append,List.length_append]
  unfold total collect sections
  rw [List.drop_drop]

theorem stop (h : (sections m n r i j).isEmpty) : Report keep m n r i j 0 := by
  refine ⟨no_sections h,?_⟩
  rw [total,List.isEmpty_iff.mp h]
  rfl

theorem report (a : 0 < r) (b : i ≤ n) (z : Report keep m n r i 0 d) :
    AllFound keep m n r ∧ (total m n r i 0).length = d :=
  ⟨checked_sections a b z.1,z.2⟩

end Xu.Tiling.LevelSearch.Quick
