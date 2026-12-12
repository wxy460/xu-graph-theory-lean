import XuGraph.Chapter02.PrimLabels

namespace Xu.DGraph
open Finset
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [LinearOrder W] [AddCommMonoid W]
  (D : DGraph V E) (w : E → W) (es : List E) (r : V) {n : ℕ}

def primNumbers : ℕ → V → WithTop W
  | 0, v => if v = r then 0 else ⊤
  | k+1, v =>
    let s := D.primRun w es r k
    if v ∈ s.seen then primNumbers k v else D.primLabel w es s.seen v

omit [AddCommMonoid W] in
theorem prim_new_vertex (all : ∀ e, e ∈ es) {a : E} {s : PrimState V E}
    (p : D.primPick w es s.seen = some a) :
    (D.primAdd s a).seen = insert (D.outsideEnd s.seen a) s.seen := by
  have z := (side_ne _ _).mp (D.pick_spec w es (sideOf s.seen) all p).1
  by_cases t : D.tail a ∈ s.seen
  · simp [primAdd,outsideEnd,t,insert_comm (D.tail a) (D.head a)]
  have b : D.head a ∈ s.seen := by tauto
  simp [primAdd,outsideEnd,t,b]

omit [AddCommMonoid W] in
theorem prim_next [Fintype V] (all : ∀ e, e ∈ es) (c : D.Connected) (lt : n+1 < D.order) :
    let s := D.primRun w es r n
    ∃ a, D.primPick w es s.seen = some a ∧ D.primRun w es r (n+1) = D.primAdd s a := by
  let s := D.primRun w es r n
  have g : D.PrimGood w r n s := D.prim_good w es r all c n (by omega)
  have l : s.seen.card < (univ : Finset V).card := by rw [g.1,card_univ];exact lt
  obtain ⟨v,_,m⟩ := exists_mem_notMem_of_card_lt_card l
  have ne : sideOf s.seen r ≠ sideOf s.seen v :=
    (side_ne r v).mpr fun e => m (e.mp g.2.2.1)
  obtain ⟨a,h⟩ := D.pick_exists w es _ all c ne
  refine ⟨a,h,?_⟩
  simp only [primRun,primPick,show D.lightEdge w es (sideOf (D.primRun w es r n).seen) =
    some a from h]

theorem prim_update (all : ∀ e, e ∈ es) {a : E} (v : V)
    (h : D.primPick w es (D.primRun w es r n).seen = some a)
    (m : v ∉ (D.primRun w es r (n+1)).seen) :
    D.primNumbers w es r (n+2) v =
      min (D.primNumbers w es r (n+1) v)
        (D.primLabel w es {D.outsideEnd (D.primRun w es r n).seen a} v) := by
  have upd : (D.primRun w es r (n+1)).seen =
      insert (D.outsideEnd (D.primRun w es r n).seen a) (D.primRun w es r n).seen := by
    simp only [primRun,h]
    exact D.prim_new_vertex w es all h
  have b : v ∉ (D.primRun w es r n).seen := fun l => m (upd.symm ▸ mem_insert_of_mem l)
  rw [primNumbers,primNumbers]
  simp only [if_neg m,if_neg b]
  rw [upd,D.label_relax w es all]

theorem prim_label_sum [Fintype V] (all : ∀ e, e ∈ es) (c : D.Connected)
    (n : ℕ) (lt : n < D.order) :
    let s := D.primRun w es r n
    ∑ v ∈ s.seen, D.primNumbers w es r n v = (↑(s.chosen.sum w) : WithTop W) := by
  induction n with
  | zero => simp [primRun,primNumbers]
  | succ n ih =>
    let s := D.primRun w es r n
    obtain ⟨a,h,eq⟩ := D.prim_next w es r all c lt
    obtain ⟨m,_⟩ := D.links_pick w es all h
    have g : D.PrimGood w r n s := D.prim_good w es r all c _ (by omega)
    have t : a ∉ s.chosen := by
      intro ma
      have f := g.2.2.2.1 a ma
      apply m
      unfold outsideEnd
      split <;> first | exact f.1 | exact f.2
    dsimp only
    rw [eq,D.prim_new_vertex w es all h,sum_insert m]
    change _ + _ = (↑((insert a s.chosen).sum w) : WithTop W)
    rw [sum_insert t,WithTop.coe_add]
    congr 1
    · rw [primNumbers]
      simp only [if_neg m,(D.label_minimum w es all h).1]
    refine Eq.trans (sum_congr rfl (g := D.primNumbers w es r n) ?_) (ih (by omega))
    intro i mi
    rw [primNumbers]
    exact if_pos mi

end Xu.DGraph
