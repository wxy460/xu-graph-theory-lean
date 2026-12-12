import XuGraph.Chapter02.ScanInvariant

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [AddCommMonoid W] [LinearOrder W]
  (D : DGraph V E) (w : E → W) {A : V → V → Option E}
  {s : DijkstraState V E W} {t : DistanceScan V E W} {p : E × W}

def Recorded (s : DijkstraState V E W) (t : DistanceScan V E W) :=
  (t.taken.map Prod.fst).toFinset = s.tree.chosen ∧
  ∀ p ∈ t.taken, D.head p.1 ∈ s.tree.seen ∧ s.dist (D.head p.1) = p.2

theorem record_step (r : D.Recorded s t) (h : D.Ready w s t) (pick : scanChoice t = some p) :
    D.Recorded (D.shortestAdd w s p.1) (D.scanAdd w A t p) := by
  obtain ⟨m,eq,_⟩ := D.scan_minimum w h pick
  constructor
  · simp only [scanAdd,List.map_cons,List.toFinset_cons,r.1,shortestAdd,grow]
  intro q b
  rcases List.mem_cons.mp b with rfl|old
  · exact ⟨mem_insert_self _ _,(Function.update_self _ _ _).trans eq⟩
  obtain ⟨v,l⟩ := r.2 q old
  have z : D.head q.1 ≠ D.head p.1 := fun a => m.2 (show D.head p.1 ∈ s.tree.seen from a ▸ v)
  exact ⟨mem_insert_of_mem v,(Function.update_of_ne z _ _).trans l⟩

variable [IsOrderedCancelAddMonoid W] (vs : List V) (r : V)

theorem scan_invariant (tab : D.ArcTable A) (all : ∀ v, v ∈ vs) (pos : ∀ e, 0 ≤ w e) (n : ℕ) :
    let t := D.scanRun w A vs r n
    ∃ k s, D.Accurate w r k s ∧ D.Ready w s t ∧ D.Recorded s t ∧
      (k = n ∨ ∀ a, ¬ D.Leaves s.tree.seen a) := by
  induction n with
  | zero => exact ⟨0,_,D.accurate_start w [] r pos,D.ready_start w tab vs all,
      ⟨rfl,fun p m => (List.not_mem_nil m).elim⟩,.inl rfl⟩
  | succ n ih =>
    obtain ⟨k,s,g,h,u,b⟩ := ih
    rw [scanRun]
    cases pick : scanChoice (D.scanRun w A vs r n) with
    | none => exact ⟨k,s,g,h,u,.inr (D.scan_done w h pick)⟩
    | some p =>
      obtain ⟨m,_,l⟩ := D.scan_minimum w h pick
      exact ⟨k+1,_,D.accurate_minimum w r pos g m l,D.ready_step w tab h pick,
        D.record_step w u h pick,.inl (congrArg (·+1) (b.resolve_right fun z => z _ m))⟩

theorem scan_correct [Fintype V] (tab : D.ArcTable A) (all : ∀ v, v ∈ vs)
    (pos : ∀ e, 0 ≤ w e) (reach : ∀ v, D.Reaches r v) :
    let t := D.scanRun w A vs r (D.order-1)
    ∃ d, D.ShortestOutTree w r (t.taken.map Prod.fst).toFinset d ∧
      d r = 0 ∧ ∀ p ∈ t.taken, d (D.head p.1) = p.2 := by
  obtain ⟨k,s,g,_,f,b⟩ := D.scan_invariant w vs r tab all pos (D.order-1)
  haveI := D.vertices
  have pos' : 0 < D.order := Fintype.card_pos
  have full : s.tree.seen = univ := by
    rcases b with eq|noneLeft
    · exact eq_univ_of_card _ (g.1.1.trans ((congrArg (·+1) eq).trans (Nat.sub_add_cancel pos')))
    apply eq_univ_iff_forall.mpr
    intro v
    by_contra out
    obtain ⟨e,m⟩ := (D.reach_iff_cut _ _).mp (reach v) s.tree.seen g.1.2.2.1 out
    exact noneLeft _ m
  have eq : k = D.order - 1 := by
    have c := g.1.1
    rw [full,card_univ] at c
    unfold order
    omega
  subst k
  refine ⟨s.dist,?_,g.2.1,fun p h => (f.2 p h).2⟩
  rw [f.1]
  refine ⟨D.rooted_final r g.1,fun v => ?_⟩
  obtain ⟨p,j,_,t,e,l⟩ := g.2.2 v (full.symm ▸ mem_univ _)
  exact ⟨p,⟨p.simple_path D.compatible j,e.symm ▸ l⟩,t,e⟩

end Xu.DGraph
