import XuGraph.Chapter05.SearchTrail

namespace Xu.Hungarian

variable {X Y E : Type*}

structure Report (X Y E : Type*) where
  answer : Finset E
  final : Outcome X Y E
  rounds : List (Finset E × Outcome X Y E)

def Report.log (h : Report X Y E) := h.rounds ++ [(h.answer,h.final)]

def Report.before (h : Report X Y E) (M : Finset E) (q : Outcome X Y E) :=
  { h with rounds := (M,q) :: h.rounds }

section
variable [DecidableEq X] [DecidableEq Y] [DecidableEq E]
  (L : E → X) (R : E → Y) (A : List E) (xs : List X) (many : Bool)

def roots (M : Finset E) : Finset X :=
  let taken := M.image L
  if many then xs.toFinset \ taken else
    ((xs.find? (fun x => decide (x ∉ taken))).toList).toFinset

def round (M : Finset E) : Outcome X Y E :=
  search L R A M (A.length + 1) (start (roots L xs many M))

def solve : ℕ → Finset E → Report X Y E
  | 0, M => ⟨M,⟨start ∅,none,[]⟩,[]⟩
  | n+1, M =>
    let q := round L R A xs many M
    match q.path with
    | none => ⟨M,q,[]⟩
    | some P => (solve n (change M P)).before M q

def run (M : Finset E) := solve L R A xs many (xs.length + 1) M

inductive Execution : Finset E → Report X Y E → Prop
  | stop {M q} (t : Trace L R A M (start (roots L xs many M)) q) (p : q.path = none) :
      Execution M ⟨M,q,[]⟩
  | more {M q P r} (t : Trace L R A M (start (roots L xs many M)) q)
      (p : q.path = some P) (c : Execution (change M P) r) : Execution M (r.before M q)

end

variable {L : E → X} {R : E → Y} {A : List E} {xs : List X} {many : Bool}
  {M : Finset E} {r : Report X Y E} [DecidableEq X]

theorem root_mem {x : X} (a : x ∈ roots L xs many M) : x ∈ xs ∧ x ∉ M.image L := by
  unfold roots at a
  simp only at a
  split at a
  · simpa using a
  simp only [List.mem_toFinset,Option.mem_toList] at a
  have t := List.find?_some a
  exact ⟨List.mem_of_find?_eq_some a,of_decide_eq_true t⟩

theorem root_count (xs : List X) (M : Finset E) (L : E → X) :
    (roots L xs false M).card ≤ 1 := by
  simp only [roots,Bool.false_eq_true,if_false]
  cases xs.find? (fun x => decide (x ∉ M.image L)) <;> simp

theorem root_empty :
    roots L xs many M = ∅ ↔ ∀ x ∈ xs, x ∈ M.image L := by
  constructor
  · intro h
    cases many
    · simpa [roots] using h
    intro x i
    by_contra n
    have u : x ∈ roots L xs true M := by simp [roots,i,n]
    simp [h] at u
  intro h
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun x a =>
    (root_mem a).2 (h _ (root_mem a).1))

variable [Nonempty Y]

theorem begin_round (xs : List X) (many : Bool) (m : (Ports.graph L R).FreeEdges M)
    (a : ∀ e ∈ M, e ∈ A) : Valid L R A M (roots L xs many M) (start (roots L xs many M)) :=
  init m a fun e i h => (root_mem h).2 (Finset.mem_image.mpr ⟨e,i,rfl⟩)

theorem bound (m : (Ports.graph L R).FreeEdges M) (x : ∀ x, x ∈ xs) : M.card ≤ xs.length := by
  rw [← Finset.card_image_of_injOn ((Ports.free L R _).mp m).1]
  exact (Finset.card_le_card (show M.image L ⊆ xs.toFinset from
    fun i _ => List.mem_toFinset.mpr (x i))).trans xs.toFinset_card_le

variable [DecidableEq Y] [DecidableEq E] [Finite E]

theorem solve_correct {n} (m : (Ports.graph L R).FreeEdges M)
    (a : ∀ e ∈ M, e ∈ A) (x : ∀ x, x ∈ xs) (k : xs.length < n + M.card) :
    Execution L R A xs many M (solve L R A xs many n M) := by
  induction n generalizing M with
  | zero => have := bound m x;omega
  | succ n ih =>
    have v := begin_round xs many m a
    have t : Trace L R A M (start (roots L xs many M)) (round L R A xs many M) :=
      search_trace v (by omega)
    rw [solve]
    cases p : (round L R A xs many M).path with
    | none => exact Execution.stop t p
    | some P =>
      obtain ⟨j,u,b⟩ := t.increase v p
      exact Execution.more t p (ih j b (by omega))

theorem run_correct (many : Bool) (m : (Ports.graph L R).FreeEdges M)
    (a : ∀ e ∈ M, e ∈ A) (x : ∀ x, x ∈ xs) :
    Execution L R A xs many M (run L R A xs many M) :=
  solve_correct m a x (by omega)

theorem Execution.finish (t : Execution L R A xs many M r)
    (m : (Ports.graph L R).FreeEdges M) (a : ∀ e ∈ M, e ∈ A) :
    Valid L R A r.answer (roots L xs many r.answer) r.final.state ∧
    Closed L R A r.final.state ∧ r.final.path = none ∧
    r.answer.card = M.card + r.rounds.length := by
  induction t with
  | stop s p =>
    exact ⟨s.valid (begin_round _ _ m a),(s.blocked p).1,p,rfl⟩
  | more s p _ ih =>
    obtain ⟨g,i,j⟩ := s.increase (begin_round _ _ m a) p
    obtain ⟨v,w,u,d⟩ := ih g j
    exact ⟨v,w,u,by simp only [Report.before,List.length_cons];omega⟩

end Xu.Hungarian
