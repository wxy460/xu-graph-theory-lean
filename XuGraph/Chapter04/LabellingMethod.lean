import XuGraph.Chapter04.NumericLabels

namespace Xu.Marking
variable {V E R : Type*}

structure Pass (V E R : Type*) where
  flow : E → R
  marks : LabelQueue V (E × Bool)

structure Result (V E R : Type*) where
  last : Pass V E R
  history : List (Pass V E R)

def addPass (r : Result V E R) (p : Pass V E R) : Result V E R :=
  ⟨r.last,p :: r.history⟩

variable [Fintype V] [DecidableEq V] [DecidableEq E]
  [LinearOrder R] [Zero R] [Add R] [Sub R]

@[noinline] def change (c f : E → R) (path : List (E × Bool)) : (E → R) × R :=
  let b := amount c f path
  (adjust f path b,b)

def run (D : DGraph V E) (s t : V) (out : V → List (E × Bool)) (c : E → R) :
    ℕ → (E → R) → Result V E R
  | 0, f => ⟨⟨f,LabelQueue.initial s⟩,[]⟩
  | k+1, f =>
    let Q := labels D s t out c f
    if t ∈ Q.entries then
      let path := (Q.trace t).reverse
      let g := (change c f path).1
      addPass (run D s t out c k g) ⟨f,Q⟩
    else ⟨⟨f,Q⟩,[]⟩

variable [Fintype E]

def solve (D : DGraph V E) (s t : V) (out : V → List (E × Bool)) (c f : E → R) :=
  run D s t out c (Fintype.card E * (Fintype.card V / 2) + 1) f

variable (N : CapacityNetwork V E) (φ : R → ℝ) {out : V → List (E × Bool)} {c f : E → R}

def Correct (f : E → R) (r : Result V E R) :=
  let g := φ ∘ r.last.flow
  N.Iterates N.Shortest r.history.length (φ ∘ f) g ∧
    ∃ C : N.Cut, C.side = {x | x ∈ r.last.marks.entries} ∧
      N.Maximum g ∧ N.Minimum C ∧ N.value g = N.capacity C

theorem run_correct (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e)
    (o : LabelQueue.Covers N.graph.paired out) (h : N.Flow (φ ∘ f))
    (n : ℕ) (b : (N.remainingPairs (φ ∘ f)).card < n) :
    Correct N φ f (run N.graph N.source N.sink out c n f) := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    let Q := labels N.graph N.source N.sink out c f
    have t := N.labelling o (agrees a u h.1)
    rw [run]
    dsimp only
    rcases t with ⟨m,p,rev,s,_⟩|⟨m,_,eq⟩
    · rw [if_pos (show N.sink ∈ Q.entries from m)]
      let g := revise c f (Q.trace N.sink).reverse
      have j : φ ∘ g = N.augment (φ ∘ f) p := by
        unfold g
        rw [← show p.edges.reverse = Q.trace N.sink from rev,List.reverse_reverse]
        exact revision_cast a u h s.1
      have k : N.Flow (φ ∘ g) := j.symm ▸ (N.augmented h s.1).1
      have z := N.remaining_decreases s
      obtain ⟨l,w⟩ := ih k (by rw [j];omega)
      rw [j] at l
      exact ⟨.step s l,w⟩
    rw [if_neg (show N.sink ∉ Q.entries from m)]
    have d : ¬N.Augmentable (φ ∘ f) := by
      intro v
      have l := (N.reaches_sink _).mpr v
      rw [← eq] at l
      exact m l
    exact ⟨.done _,N.reachableCut _ d,eq.symm,N.finish h d⟩

theorem solve_correct (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e)
    (o : LabelQueue.Covers N.graph.paired out) (h : N.Flow (φ ∘ f)) :
    let r := solve N.graph N.source N.sink out c f
    Correct N φ f r ∧ 2*r.history.length ≤ Fintype.card V * Fintype.card E := by
  have k := run_correct N φ a u o h _ (Nat.lt_succ_of_le (N.remaining_bound _))
  exact ⟨k,(N.edmonds_karp_bound k.1).2⟩

omit [DecidableEq E] [LinearOrder R] [Zero R] [Add R] [Sub R] in
theorem correct_integral (i : N.Integral) (b : N.IntegralFlow (φ ∘ f)) {r : Result V E R}
    (h : Correct N φ f r) :
    N.IntegralFlow (φ ∘ r.last.flow) ∧
      N.value (φ ∘ f) + r.history.length ≤ N.capacity N.sourceCut := by
  have p := N.shortest_iterations h.1
  exact ⟨(N.integer_iterations i b p).1,N.integer_bound i b p⟩

theorem rational (N : CapacityNetwork V E) {c f : E → ℚ} (u : ∀ e, (c e : ℝ) = N.weight e)
    (o : LabelQueue.Covers N.graph.paired out) (h : N.Flow ((Rat.cast : ℚ → ℝ) ∘ f)) :
    Correct N Rat.cast f (solve N.graph N.source N.sink out c f) :=
  (solve_correct N Rat.cast rat_arithmetic u o h).1

theorem natural (N : CapacityNetwork V E) {c f : E → ℕ} (u : ∀ e, (c e : ℝ) = N.weight e)
    (o : LabelQueue.Covers N.graph.paired out) (h : N.Flow ((Nat.cast : ℕ → ℝ) ∘ f)) :
    Correct N Nat.cast f (solve N.graph N.source N.sink out c f) :=
  (solve_correct N Nat.cast nat_arithmetic u o h).1

end Xu.Marking
