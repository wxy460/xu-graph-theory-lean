import XuGraph.Chapter04.AxisRooted

namespace Xu.Tiling.LevelSearch.Reduced.Quick
open Wide

def inspect (keep : Bands → Bool) (n : ℕ) (t : List Arc) (c : ℕ) :=
  actual (clean n c) fun v =>
  fastSlot v 0 == 0 && fastSlot v 1 != 0 && balanced n t v &&
    (clash n t (Wide.values n v) ((c >>> 16) &&& 63) ((c >>> 38) &&& 63) ||
      keep (frame n t v))

def batch (keep : Bands → Bool) (n : ℕ) : List (List Arc) → ℕ → ℕ → Bool
  | [],c,d => c == 0 && d == 0
  | _::_,_,0 => false
  | t::l,c,d+1 => inspect keep n t c && batch keep n l (c >>> (22*(n+1))) d

variable {m n k i j c d e w r s : ℕ} {keep : Bands → Bool}

theorem same (l : List (List Arc)) (c d : ℕ) :
    batch keep n l c d = Wide.batch keep n l c d := by
  induction l generalizing c d with
  | nil => rfl
  | cons t l ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [batch,Wide.batch,ih,inspect,actual_eq,Wide.inspect]
      simp only [Bool.or_comm]

def roots (m n : ℕ) := (rooted m n).flatMap (initial n)

def jobs (m n r s : ℕ) : ℕ → List Job
  | 0 => ((roots m n).drop r).take s
  | i+1 => (jobs m n r s i).flatMap (expand n (i+1))

theorem completed (b : i ≤ n) :
    (jobs m n r s i).flatMap (finish n i) =
      (((roots m n).drop r).take s).flatMap (finish n 0) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [jobs,List.flatMap_assoc,← ih (by omega)]
    exact congrArg (fun f => List.flatMap f (jobs m n r s i)) (funext (unfold_step b))

def part (m n r s k j w : ℕ) :=
  (((jobs m n r s k).drop j).take w).flatMap (finish n k)

def tail (m n r s k j : ℕ) := ((jobs m n r s k).drop j).flatMap (finish n k)

def Report (keep : Bands → Bool) (m n r s k j d : ℕ) :=
  Accepted keep n (tail m n r s k j) ∧ (tail m n r s k j).length = d

theorem advance (a : 0 < n) (v : batch keep n (part m n r s k j w) c d)
    (t : Report keep m n r s k (j+w) e) : Report keep m n r s k j (d+e) := by
  have eq : tail m n r s k j = part m n r s k j w ++ tail m n r s k (j+w) := by
    unfold tail part
    rw [← List.drop_drop,← List.flatMap_append,List.take_append_drop]
  rw [same] at v
  obtain ⟨u,l⟩ := Wide.batch_valid a v
  unfold Report
  rw [eq,List.length_append,l,t.2]
  refine ⟨?_,rfl⟩
  intro z h
  exact (List.mem_append.mp h).elim (u z) (t.1 z)

theorem stop (h : ((jobs m n r s k).drop j).isEmpty) : Report keep m n r s k j 0 := by
  simp [Report,Accepted,tail,List.isEmpty_iff.mp h]

def rest (m n r : ℕ) := ((roots m n).drop r).flatMap (finish n 0)

def Section (keep : Bands → Bool) (m n r d : ℕ) :=
  Accepted keep n (rest m n r) ∧ (rest m n r).length = d

theorem join (b : k ≤ n) (v : Report keep m n r s k 0 d) (t : Section keep m n (r+s) e) :
    Section keep m n r (d+e) := by
  have eq : rest m n r = tail m n r s k 0 ++ rest m n (r+s) := by
    unfold rest tail
    rw [List.drop_zero,completed b,← List.drop_drop,← List.flatMap_append,List.take_append_drop]
  unfold Section
  rw [eq,List.length_append,v.2,t.2]
  refine ⟨?_,rfl⟩
  intro z h
  exact (List.mem_append.mp h).elim (v.1 z) (t.1 z)

theorem done (h : ((roots m n).drop r).isEmpty) : Section keep m n r 0 := by
  simp [Section,Accepted,rest,List.isEmpty_iff.mp h]

theorem summary (a : 0 < n) (l : m ≤ 31) (v : Section keep m n 0 d) :
    Found keep m n ∧ (selected m n).length = d := by
  have e : rest m n 0 = selected m n := by
    rw [rest,List.drop_zero,roots,selected,List.flatMap_assoc]
    refine congrArg (fun f => List.flatMap f (rooted m n)) ?_
    funext g
    rw [← beginRows_eq a]
    simp [initial,finish,beginRows,List.flatMap_map]
  rw [Section,e] at v
  exact ⟨fun t h x => v.1 t h (x ▸ l),v.2⟩

end Xu.Tiling.LevelSearch.Reduced.Quick
