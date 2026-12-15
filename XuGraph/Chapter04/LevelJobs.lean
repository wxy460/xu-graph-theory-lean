import XuGraph.Chapter04.LevelCompact

namespace Xu.Tiling.LevelSearch.Reduced
abbrev Job := List Arc × List Group

def initial (n : ℕ) (g : ℕ × ℕ × List Group) : List Job :=
  (divide n 2 g.1 g.2.2).map fun t => (t.1.map (0,·), (g.2.1,1)::t.2)

def expand (n i : ℕ) (j : Job) : List Job :=
  match j.2 with
  | [] => []
  | (d,s)::gs =>
    (divide (n-i) (i+1) d (seg d (s-1) ++ gs)).map fun t =>
      (j.1 ++ t.1.map (i,·),t.2)

def jobs (m n : ℕ) : ℕ → List Job
  | 0 => (marks m n).flatMap (initial n)
  | i+1 => (jobs m n i).flatMap (expand n (i+1))

def finish (n i : ℕ) (j : Job) : List (List Arc) :=
  (compact j.2 (unfoldRows (n-i) (i+1))).map fun t => j.1 ++ t

variable {m n k i j c d e w : ℕ} {keep : Bands → Bool}

theorem unfold_step (a : i < n) (j : Job) :
    (expand n (i+1) j).flatMap (finish n (i+1)) = finish n i j := by
  obtain ⟨p,g⟩ := j
  have h : n-i = n-(i+1)+1 := by omega
  cases g with
  | nil => simp [expand,finish,h,unfoldRows]
  | cons g l =>
    obtain ⟨d,s⟩ := g
    simp only [expand,finish,List.flatMap_map,compact_eq,unfoldRows_eq]
    rw [h,fill,List.map_flatMap]
    simp [List.map_map,Function.comp_def,List.append_assoc]

theorem completed (a : 0 < n) (b : i ≤ n) :
    (jobs m n i).flatMap (finish n i) = graphs m n := by
  induction i with
  | zero =>
    unfold graphs
    rw [jobs,List.flatMap_assoc]
    refine congrArg (fun f => List.flatMap f (marks m n)) ?_
    funext g
    rw [← beginRows_eq a]
    simp [initial,finish,beginRows,List.flatMap_map]
  | succ i ih =>
    rw [jobs,List.flatMap_assoc,← ih (by omega)]
    exact congrArg (fun f => List.flatMap f (jobs m n i)) (funext (unfold_step b))

def part (m n k j w : ℕ) :=
  (((jobs m n k).drop j).take w).flatMap (finish n k)

def tail (m n k j : ℕ) := ((jobs m n k).drop j).flatMap (finish n k)

def Report (keep : Bands → Bool) (m n k j d : ℕ) :=
  Wide.Accepted keep n (tail m n k j) ∧ (tail m n k j).length = d

theorem advance (a : 0 < n) (v : Wide.batch keep n (part m n k j w) c d)
    (t : Report keep m n k (j+w) e) : Report keep m n k j (d+e) := by
  have eq : tail m n k j = part m n k j w ++ tail m n k (j+w) := by
    unfold tail part
    rw [← List.drop_drop,← List.flatMap_append,List.take_append_drop]
  obtain ⟨r,l⟩ := Wide.batch_valid a v
  unfold Report
  rw [eq,List.length_append,l,t.2]
  refine ⟨?_,rfl⟩
  intro u h
  exact (List.mem_append.mp h).elim (r u) (t.1 u)

theorem stop (h : ((jobs m n k).drop j).isEmpty) : Report keep m n k j 0 := by
  simp [Report,Wide.Accepted,tail,List.isEmpty_iff.mp h]

theorem summary (a : 0 < n) (b : k ≤ n) (l : m ≤ 31) (v : Report keep m n k 0 d) :
    Enough keep m n ∧ (graphs m n).length = d := by
  have e : tail m n k 0 = graphs m n := by rw [tail,List.drop_zero,completed a b]
  rw [Report,e] at v
  exact ⟨fun t h x => v.1 t h (x ▸ l),v.2⟩

end Xu.Tiling.LevelSearch.Reduced
