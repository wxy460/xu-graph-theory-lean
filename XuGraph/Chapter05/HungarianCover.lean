import XuGraph.Chapter05.Hungarian

namespace Xu.Hungarian
open Sum Set

variable {X Y E : Type*} {L : E → X} {R : E → Y} {A : List E} {xs : List X}
  {M : Finset E} {r : Report X Y E} {U : Finset X} {D : Frame X Y E}

section
variable [Fintype X] [DecidableEq X]

def Frame.cover (D : Frame X Y E) := (Finset.univ \ D.S).disjSum D.T

theorem Frame.count (d : D.S.card = U.card + D.T.card) :
    D.cover.card + U.card = Fintype.card X := by
  rw [Frame.cover,Finset.card_disjSum,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ]
  have := Finset.card_le_univ D.S
  omega

variable [Nonempty Y]

theorem Closed.hits (h : Closed L R A D) (a : ∀ e, e ∈ A) :
    (Ports.graph L R).Hits (↑D.cover) := by
  apply (Ports.hits L R _).mpr
  intro e
  by_cases d : L e ∈ D.S
  · right
    simpa [Frame.cover] using h e (a e) d
  left
  simp [Frame.cover,d]

omit [Fintype X] [DecidableEq X] in
theorem Closed.neighbors (h : Closed L R A D) (v : Valid L R A M U D) (a : ∀ e, e ∈ A) :
    (Ports.graph L R).neighbors (inl '' (↑D.S : Set X)) =
      inr '' (↑D.T : Set Y) := by
  ext z
  constructor
  · rintro ⟨_,_,⟨x,i,rfl⟩,e,j⟩
    simp [Ports.graph] at j
    exact ⟨_,h e (a e) (j.1.symm ▸ i),j.2⟩
  rintro ⟨y,i,rfl⟩
  obtain ⟨e,m,rfl⟩ := v.right _ i
  exact ⟨by simp,_,⟨_,(v.paired e m).mpr i,rfl⟩,e,rfl⟩

theorem outside_count (x : ∀ x, x ∈ xs) (m : (Ports.graph L R).FreeEdges M) :
    M.card + (roots L xs true M).card = Fintype.card X := by
  have q : xs.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall (fun y => List.mem_toFinset.mpr (x y))
  have c := Finset.card_le_univ (M.image L)
  have t := Finset.card_image_of_injOn ((Ports.free L R _).mp m).1
  simp only [roots,if_true,q,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  omega

theorem full_left {many : Bool} (x : ∀ x, x ∈ xs) (m : (Ports.graph L R).FreeEdges M)
    (e : roots L xs many M = ∅) : M.card = Fintype.card X := by
  have c := outside_count x m
  rw [root_empty.mpr (root_empty.mp e),Finset.card_empty,Nat.add_zero] at c
  exact c

variable [DecidableEq Y] [DecidableEq E] [Finite E] [Fintype Y]

theorem maximum (m : (Ports.graph L R).FreeEdges M) (x : ∀ x, x ∈ xs) (a : ∀ e, e ∈ A) :
    let u := run L R A xs true M
    (Ports.graph L R).FreeEdges u.answer ∧
    (Ports.graph L R).Hits (↑u.final.state.cover) ∧ u.answer.card = u.final.state.cover.card ∧
    ∀ N, (Ports.graph L R).FreeEdges N → N.ncard ≤ u.answer.card := by
  obtain ⟨v,h,_⟩ := (run_correct true m (fun e _ => a e) x).finish m (fun e _ => a e)
  have c := Frame.count v.size
  have t := outside_count x v.free
  have z := h.hits a
  have d := Nat.add_right_cancel (t.trans c.symm)
  refine ⟨v.free,z,d,fun _ f => ?_⟩
  rw [d,← ncard_coe_finset]
  exact f.weak z

theorem matching_cover [Nonempty E] (m : (Ports.graph L R).FreeEdges M) (x : ∀ x, x ∈ xs)
    (a : ∀ e, e ∈ A) :
    let u := run L R A xs true M
    (Ports.graph L R).MaximumMatching (↑u.answer) ∧
    (Ports.graph L R).MinimumCover (↑u.final.state.cover) := by
  obtain ⟨f,h,c,b⟩ := maximum m x a
  have l : (Ports.graph L R).Loopless := by intro e;simp [UGraph.Loop,Ports.graph]
  have p := b _ (UGraph.Matching.singleton l (Classical.arbitrary E)).free
  rw [ncard_singleton] at p
  refine UGraph.optimal_pair (f.matching l ?_) (h.cover l) ?_
  · exact Finset.coe_nonempty.mpr (Finset.card_pos.mp p)
  rwa [ncard_coe_finset,ncard_coe_finset]

theorem decision (m : (Ports.graph L R).FreeEdges M) (x : ∀ x, x ∈ xs) (a : ∀ e, e ∈ A)
    (eq : Fintype.card X = Fintype.card Y) :
    let u := run L R A xs false M
    let D := u.final.state
    (Ports.graph L R).PerfectMatching (↑u.answer) ∨
      ((Ports.graph L R).neighbors (inl '' (↑D.S : Set X)) = inr '' (↑D.T : Set Y) ∧
        D.S.card = D.T.card + 1 ∧ ¬∃ N, (Ports.graph L R).PerfectMatching N) := by
  let u := run L R A xs false M
  obtain ⟨v,h,_⟩ := (run_correct false m (fun e _ => a e) x).finish m (fun e _ => a e)
  by_cases e : roots L xs false u.answer = ∅
  · left
    have c := full_left x v.free e
    have p : 0 < u.answer.card := c.symm ▸ eq.symm ▸ Fintype.card_pos
    have l : (Ports.graph L R).Loopless := by intro i;simp [UGraph.Loop,Ports.graph]
    apply (v.free.matching l (Finset.coe_nonempty.mpr (Finset.card_pos.mp p))).perfect_iff.mpr
    rw [ncard_coe_finset,Nat.card_eq_fintype_card,Fintype.card_sum,c,eq,two_mul]
  right
  have j : (roots L xs false u.answer).card = 1 := le_antisymm (root_count _ _ _)
    (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr e))
  have d := v.size
  have t := Frame.count v.size
  rw [j,add_comm] at d
  rw [j] at t
  refine ⟨h.neighbors v a,d,?_⟩
  rintro ⟨N,w⟩
  have k := w.1.free.weak (h.hits a)
  rw [ncard_coe_finset] at k
  have b := w.count
  rw [Nat.card_eq_fintype_card,Fintype.card_sum] at b
  omega

end
end Xu.Hungarian
