import XuGraph.Chapter03.DMPExamples

namespace Xu.DMP

def grow (g : List Edge) (seen : List Route) : Option Route :=
  let root (x : ℕ) := seen.find? fun p => p.head? == some x
  g.findSome? fun (a,b) =>
    match root a,root b with
    | some p,none => some (b :: p)
    | none,some p => some (a :: p)
    | _,_ => none

def explore (g : List Edge) (targets : Route) (seen : List Route) : ℕ → Option Route
  | 0 => none
  | k+1 => do
    let p ← grow g seen
    if targets.contains (p.headD 0) then some p.reverse else explore g targets (p :: seen) k

def initial (g : List Edge) : Option Route := do
  let (x,y) ← g.head?
  explore g.tail [y] [[x]] g.length

def Branch.path (b : Branch) : Option Route := do
  let x ← b.pins.head?
  explore b.edges b.pins.tail [[x]] b.edges.length

def Stage.next (s : Stage) : Option Move := do
  let bs := s.branches
  let b ← (bs.find? fun c => c.places.length == 1).or bs.head?
  let i ← b.places.head?
  let p ← b.path
  if s.permit p i then some (p,i) else none

inductive Stop where
  | embedded
  | blocked
  | invalid
  deriving Repr, DecidableEq

def Stage.drive (s : Stage) (k : ℕ) : Stop × List Move :=
  if s.left.isEmpty then (.embedded,[])
  else if s.obstruction.isSome then (.blocked,[])
  else match k,s.next with
    | n+1,some (p,i) =>
      let r := (s.insert p i).drive n
      (r.1,(p,i) :: r.2)
    | _,_ => (.invalid,[])

def solveFrom (g : List Edge) (r : Route) : Stop × List Move :=
  match start g r with
  | some s => s.drive g.length
  | none => (.invalid,[])

def solve (g : List Edge) : Stop × List Move :=
  match initial g with
  | some r => solveFrom g r
  | none => (.invalid,[])

def Correct {n m : ℕ} [Nonempty (Fin n)] (E : Fin m → Fin n × Fin n) :=
  let G := Grid.graph E
  let g := edgeList E
  3 ≤ n → G.Simple → G.Robust Set.univ →
    ((solve g).1 ≠ .invalid ∧ ((solve g).1 = .embedded ↔ G.Planar)) ∧
    ∀ (r : Route) (s t : Stage) (q : List Move), start g r = some s → s.run q = some t →
      (t.left = [] → G.Planar) ∧ (t.obstruction.isSome → G.Nonplanar) ∧
      (t.left ≠ [] → t.obstruction = none → ∃ p i, t.permit p i)

theorem next_permitted {s : Stage} {p : Route} {i : ℕ} (h : s.next = some (p,i)) :
    s.permit p i := by
  simp only [Stage.next,bind,Option.bind] at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  dsimp only at h
  split at h
  · cases h;assumption
  contradiction

theorem decreases {s : Stage} {p : Route} {i : ℕ} (h : s.permit p i) :
    (s.insert p i).left.length < s.left.length := by
  obtain ⟨⟨l,_⟩,_,b,k,_,_,_,_,g⟩ := permitted h
  obtain ⟨v,a,rfl⟩ := List.mem_map.mp k
  obtain ⟨e,m⟩ : ∃ e, e ∈ chain p := by
    match p with
    | [] | [_] => simp at l
    | x :: y :: _ => exact ⟨edge x y,List.mem_cons_self⟩
  have w : e ∈ s.left := (cover _ _ e).mp ⟨v,a,g e m⟩
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨e,w,by simp [m]⟩

theorem drive_valid (s : Stage) (n : ℕ) :
    ∃ t, s.run (s.drive n).2 = some t ∧
      ((s.drive n).1 = .embedded → t.left = []) ∧
      ((s.drive n).1 = .blocked → t.obstruction.isSome) ∧
      (s.drive n).2.length + t.left.length ≤ s.left.length := by
  induction n generalizing s with
  | zero =>
    rw [Stage.drive.eq_def]
    split
    · exact ⟨s,rfl,fun _ => by simpa using ‹s.left.isEmpty›,by simp,by simp⟩
    split
    · exact ⟨s,rfl,by simp,fun _ => by assumption,by simp⟩
    exact ⟨s,rfl,by simp,by simp,by simp⟩
  | succ n ih =>
    rw [Stage.drive.eq_def]
    split
    · exact ⟨s,rfl,fun _ => by simpa using ‹s.left.isEmpty›,by simp,by simp⟩
    split
    · exact ⟨s,rfl,by simp,fun _ => by assumption,by simp⟩
    cases h : s.next with
    | none => exact ⟨s,rfl,by simp,by simp,by simp⟩
    | some m =>
      obtain ⟨p,i⟩ := m
      have k := next_permitted h
      obtain ⟨t,a,b,c,d⟩ := ih (s.insert p i)
      refine ⟨t,?_,b,c,?_⟩
      · simpa only [Stage.run,k,if_true] using a
      change ((p,i) :: ((s.insert p i).drive n).2).length + t.left.length ≤ _
      have := decreases k
      rw [List.length_cons]
      omega

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

theorem examples : (solve board.edges).1 = .embedded ∧
    (solve obstruction.edges).1 = .blocked ∧ (solve exerciseL.edges).1 = .embedded ∧
    (solve exerciseR.edges).1 = .embedded ∧ (solve five.edges).1 = .blocked ∧
    (solve threeThree.edges).1 = .blocked ∧ (solve pet.edges).1 = .blocked := by
  decide +kernel

end Xu.DMP
