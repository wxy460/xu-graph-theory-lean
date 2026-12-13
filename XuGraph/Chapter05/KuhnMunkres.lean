import XuGraph.Chapter05.AssignmentTree

namespace Xu.Assignment
open Finset Hungarian
variable {W : Type*} {n : ℕ} {M : Finset (Edge n)} {w : Board n W} {u : Label n W}
  {D : Tree n} {U : Finset (Fin n)}

structure Phase (n : ℕ) (W : Type*) where
  price : Label n W
  path : List (Edge n)
  visits : List (Label n W × Visit n)

def Phase.checks (s : Phase n W) := (s.visits.map (fun z => z.2.past.length + 1)).sum

def Phase.add (s : Phase n W) (u : Label n W) (q : Visit n) :=
  { s with visits := (u,q) :: s.visits }

structure Solution (n : ℕ) (W : Type*) where
  price : Label n W
  answer : Finset (Edge n)
  log : List (Finset (Edge n) × Phase n W)

def Solution.checks (s : Solution n W) := (s.log.map (fun z => z.2.checks)).sum

def Solution.add (s : Solution n W) (M : Finset (Edge n)) (p : Phase n W) :=
  { s with log := (M,p) :: s.log }

def seed (M : Finset (Edge n)) := roots Prod.fst (List.finRange n) false M

section
variable [AddCommGroup W] [LinearOrder W] (w : Board n W)

def query (M : Finset (Edge n)) (u : Label n W) (D : Tree n) :=
  search Prod.fst Prod.snd (allowed w u) M (n*n + 1) D

def phase (M : Finset (Edge n)) : ℕ → Label n W → Tree n → Phase n W
  | 0,u,_ => ⟨u,[],[]⟩
  | k+1,u,D =>
    let q := query w M u D
    match q.path with
    | some P => ⟨u,P,[(u,q)]⟩
    | none => (phase M k (update w u q.state) q.state).add u q

def optimize : ℕ → Label n W → Finset (Edge n) → Solution n W
  | 0,u,M => ⟨u,M,[]⟩
  | k+1,u,M =>
    let p := phase w M (n+1) u (start (seed M))
    (optimize k p.price (change M p.path)).add M p

def fromLabel (u : Label n W) (M : Finset (Edge n)) :=
  optimize w (n - M.card) u M

def kuhnMunkres [NeZero n] := fromLabel w (trivial w) ∅

end

variable [NeZero n] [AddCommGroup W] [LinearOrder W]

def Legal (w : Board n W) (u : Label n W) (M : Finset (Edge n)) :=
  Feasible w u ∧ (net n).FreeEdges (↑M) ∧ ∀ e ∈ M, e ∈ allowed w u

theorem query_trace (v : Ready w u M U D) :
    Trace Prod.fst Prod.snd (allowed w u) M D (query w M u D) := by
  apply search_trace v
  have b := List.length_filter_le (fun e : Edge n => decide (u.x e.1 + u.y e.2 = w e.1 e.2))
    (allEdges n)
  rw [board_size] at b
  exact lt_of_le_of_lt b (by omega)

theorem seed_card (v : (net n).FreeEdges (↑M)) (h : M.card < n) : (seed M).card = 1 := by
  refine le_antisymm (root_count _ _ _) (card_pos.mpr (nonempty_iff_ne_empty.mpr ?_))
  intro b
  have z := full_left (xs := List.finRange n) (by simp) v b
  rw [Fintype.card_fin] at z
  omega

variable [IsOrderedAddMonoid W]

theorem phase_correct {k : ℕ} (f : Feasible w u) (v : Ready w u M U D)
    (b : U.card = 1)
    (h : n < k + D.T.card ∨ (n ≤ k + D.T.card ∧ ¬Stuck w u D)) :
    let p := phase w M k u D
    Legal w p.price (change M p.path) ∧ (change M p.path).card = M.card + 1 ∧
      p.visits.length ≤ k ∧ p.checks + D.T.card ≤ k + n := by
  induction k generalizing D u with
  | zero =>
    have i := card_le_univ D.S
    rw [Fintype.card_fin,v.size,b] at i
    omega
  | succ k ih =>
    have t := query_trace v
    have l := t.valid v
    have i := card_le_univ (query w M u D).state.S
    rw [Fintype.card_fin,l.size,b] at i
    have d := t.depth
    rw [phase]
    cases j : (query w M u D).path with
    | some P =>
      obtain ⟨r,s,y⟩ := t.increase v j
      refine ⟨⟨f,r,y⟩,s,?_,?_⟩
      · simp
      simp only [Phase.checks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      omega
    | none =>
      obtain ⟨c,a⟩ := t.blocked j
      obtain ⟨_,_,_,g,z,_⟩ := improve f l c b
      have ds := l.size
      have e := new_edge w u (D := (query w M u D).state) (by omega)
      have r : n ≤ k + (query w M u D).state.T.card := by
        rcases h with p|⟨p,o⟩
        · omega
        have := a.resolve_left o
        omega
      obtain ⟨y,m,s,x⟩ := ih g z (.inr ⟨r,e⟩)
      refine ⟨y,m,?_,?_⟩
      · simp only [Phase.add,List.length_cons]
        omega
      simp only [Phase.add,Phase.checks,List.map_cons,List.sum_cons] at x ⊢
      omega

theorem optimize_correct {k : ℕ} (l : Legal w u M) (h : M.card + k = n) :
    let r := optimize w k u M
    Legal w r.price r.answer ∧ Perfect r.answer ∧ r.log.length = k ∧ r.checks ≤ k*(2*n+1) := by
  induction k generalizing M u with
  | zero =>
    rw [optimize]
    exact ⟨l,perfect_iff.mpr ⟨l.2.1,by omega⟩,rfl,by simp [Solution.checks]⟩
  | succ k ih =>
    have v := begin_round (List.finRange n) false l.2.1 l.2.2
    obtain ⟨b,c,_,d⟩ := phase_correct (k := n+1) l.1 v (seed_card l.2.1 (by omega)) (.inl (by omega))
    obtain ⟨p,j,g,q⟩ := ih b (by omega)
    rw [optimize]
    refine ⟨p,j,?_,?_⟩
    · simp only [Solution.add,List.length_cons,seed,g]
    simp only [Solution.add,Solution.checks,List.map_cons,List.sum_cons,seed,Nat.succ_mul] at q ⊢
    omega

theorem fromLabel_correct (l : Legal w u M) :
    let r := fromLabel w u M
    MaxWeight w r.answer ∧ weight w r.answer = total r.price ∧
    r.log.length + M.card = n ∧ r.checks ≤ n * (2*n+1) := by
  have t := Hungarian.bound (xs := List.finRange n) l.2.1 (by simp)
  rw [List.length_finRange] at t
  obtain ⟨⟨f,_,g⟩,p,j,s⟩ := optimize_correct (k := n-M.card) l (by omega)
  have a := fun e i => mem_allowed.mp (g e i)
  exact ⟨maximum p f a,tight_sum p a,by unfold fromLabel;omega,
    s.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))⟩

theorem correct (w : Board n W) :
    let r := kuhnMunkres w
    MaxWeight w r.answer ∧ weight w r.answer = total r.price ∧
    r.log.length = n ∧ r.checks ≤ n * (2*n+1) := by
  have l : Legal w (trivial w) ∅ :=
    ⟨trivial_feasible _,fun _ m => False.elim (notMem_empty _ m),by simp⟩
  simpa only [card_empty,Nat.add_zero,kuhnMunkres] using fromLabel_correct l

theorem minimum (a : W) (w : Board n W) :
    MinWeight w (kuhnMunkres (transform a w)).answer :=
  (conversion a).mp (correct _).1

end Xu.Assignment
