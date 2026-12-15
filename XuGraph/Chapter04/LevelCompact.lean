import XuGraph.Chapter04.LevelScreen

namespace Xu.Tiling.LevelSearch.Reduced

def actual {α : Type} (n : ℕ) (f : ℕ → α) :=
  match (1+n) ||| 0 with
  | 0 => f 0
  | j+1 => f j

def compact {α : Type} : List Group → (List Group → α) → α
  | [],f => f []
  | (d,s)::gs,f => actual d fun u => actual s fun v =>
    compact gs fun rs => f ((u,v)::rs)


def simpleDiv (n : ℕ) : ℕ → ℕ → List Group → List (List ℕ × List Group)
  | _,k,[] => if k == 0 then [([],[])] else []
  | i,k,(d,s)::gs =>
    if decide (n < d) then []
    else if s == 1 then
      (if d == n then []
       else (simpleDiv n (i+1) k gs).map fun t => (t.1, (d,1)::t.2)) ++
      (if d == 0 || k == 0 then []
       else (simpleDiv n (i+1) (k-1) gs).map fun t => (i::t.1,(d-1,1)::t.2))
    else
      (List.range (min s k + 1)).flatMap fun u =>
        if (d == 0 && u != 0) || (d == n && u != s) then []
        else (simpleDiv n (i+s) (k-u) gs).map fun t =>
          (List.range' i u ++ t.1, seg (d-1) u ++ seg d (s-u) ++ t.2)

def unfoldRows : ℕ → ℕ → List Group → List (List Arc)
  | 0,_,_ => [[]]
  | _+1,_,[] => []
  | n+1,i,(d,s)::gs =>
    (simpleDiv n (i+1) d (seg d (s-1) ++ gs)).flatMap fun t =>
      (compact t.2 (unfoldRows n (i+1))).map fun rest => (t.1.map (i,·)) ++ rest

def beginRows (n : ℕ) (g : ℕ × ℕ × List Group) :=
  (divide n 2 g.1 g.2.2).flatMap fun t =>
    (compact ((g.2.1,1)::t.2) (unfoldRows n 1)).map fun rest => (t.1.map (0,·)) ++ rest

@[simp] theorem actual_eq {α : Type} (n : ℕ) (f : ℕ → α) : actual n f = f n := by
  simp [actual,Nat.add_comm 1 n]

@[simp] theorem compact_eq {α : Type} (g : List Group) (f : List Group → α) :
    compact g f = f g := by
  induction g generalizing f with
  | nil => rfl
  | cons e g ih => simp [compact,ih]

theorem simpleDiv_eq (n i k : ℕ) (gs : List Group) : simpleDiv n i k gs = divide n i k gs := by
  induction gs generalizing i k with
  | nil => rfl
  | cons e gs ih =>
    obtain ⟨d,s⟩ := e
    simp only [simpleDiv,divide,ih]
    by_cases a : s = 1
    · subst s
      cases k with
      | zero => simp [List.range_succ,seg]
      | succ k =>
        rw [min_eq_left (Nat.succ_pos _)]
        simp [List.range_succ,seg,List.range']
    simp [a]

theorem unfoldRows_eq (n i : ℕ) (gs : List Group) : unfoldRows n i gs = fill n i gs := by
  induction n generalizing i gs with
  | zero => rfl
  | succ n ih =>
    cases gs with
    | nil => rfl
    | cons g l => simp [unfoldRows,fill,simpleDiv_eq,ih]

theorem beginRows_eq {n : ℕ} (a : 0 < n) (g : ℕ × ℕ × List Group) :
    beginRows n g = atMark n g := by
  simp [beginRows,atMark,extend,Nat.sub_add_cancel a,unfoldRows_eq]

end Xu.Tiling.LevelSearch.Reduced
