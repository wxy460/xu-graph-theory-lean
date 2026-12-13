import XuGraph.Chapter05.AssignmentBounds

namespace Xu.Assignment
open Finset Hungarian
variable {W : Type*} {n : ℕ} {M : Finset (Edge n)} {w : Board n W} {u : Label n W}

abbrev Tree (n : ℕ) := Frame (Fin n) (Fin n) (Edge n)
abbrev Visit (n : ℕ) := Outcome (Fin n) (Fin n) (Edge n)

def allEdges (n : ℕ) := (List.finRange n).flatMap fun i => (List.finRange n).map (fun j => (i,j))

def allowed [Add W] [DecidableEq W] (w : Board n W) (u : Label n W) :=
  (allEdges n).filter (fun e => decide (u.x e.1 + u.y e.2 = w e.1 e.2))

def neighbors [Add W] [DecidableEq W] (w : Board n W) (u : Label n W) (S : Finset (Fin n)) :=
  univ.filter fun j => ∃ i ∈ S, (i,j) ∈ allowed w u

def boundary (D : Tree n) := D.S ×ˢ (univ \ D.T)

def slack [AddCommGroup W] (w : Board n W) (u : Label n W) (e : Edge n) :=
  u.x e.1 + u.y e.2 - w e.1 e.2

def alpha [AddCommGroup W] [LinearOrder W] (w : Board n W) (u : Label n W) (D : Tree n) :=
  if h : (boundary D).Nonempty then (boundary D).inf' h (slack w u) else 0

def shift [AddCommGroup W] (u : Label n W) (D : Tree n) (a : W) : Label n W :=
  ⟨fun i => u.x i - if i ∈ D.S then a else 0,fun j => u.y j + if j ∈ D.T then a else 0⟩

def update [AddCommGroup W] [LinearOrder W] (w : Board n W) (u : Label n W) (D : Tree n) :=
  shift u D (alpha w u D)

variable {D : Tree n} {e : Edge n}
theorem board_size (n : ℕ) : (allEdges n).length = n*n := by
  simp [allEdges,List.length_flatMap]

theorem mem_allowed [Add W] [DecidableEq W] :
    e ∈ allowed w u ↔ Tight w u e := by
  rcases e with ⟨i,j⟩
  simp [allowed,allEdges,Tight]

theorem mem_boundary : e ∈ boundary D ↔ e.1 ∈ D.S ∧ e.2 ∉ D.T := by simp [boundary]

theorem available (g : D.T.card < D.S.card) : (boundary D).Nonempty := by
  obtain ⟨i,s,t⟩ := exists_mem_notMem_of_card_lt_card g
  exact ⟨(i,i),mem_boundary.mpr ⟨s,t⟩⟩

variable [AddCommGroup W] [LinearOrder W]
abbrev Stuck (w : Board n W) (u : Label n W) (D : Tree n) :=
  Closed Prod.fst Prod.snd (allowed w u) D

theorem choose (w : Board n W) (u : Label n W) (g : D.T.card < D.S.card) :
    ∃ e ∈ boundary D, alpha w u D = slack w u e := by
  rw [alpha,dif_pos (available g)]
  exact exists_mem_eq_inf' _ _

theorem alpha_le (w : Board n W) (u : Label n W) (i : e ∈ boundary D) :
    alpha w u D ≤ slack w u e := by
  rw [alpha,dif_pos (show (boundary D).Nonempty from ⟨e,i⟩)]
  exact inf'_le _ i

theorem preserve (t : e ∈ allowed w u) (h : e.1 ∈ D.S ↔ e.2 ∈ D.T) (a : W) :
    e ∈ allowed w (shift u D a) := by
  rw [mem_allowed,Tight,shift]
  rw [mem_allowed,Tight] at t
  simp only [h,← t]
  split <;> abel

theorem new_edge (w : Board n W) (u : Label n W) (g : D.T.card < D.S.card) :
    ¬Stuck w (update w u D) D := by
  intro c
  obtain ⟨e,i,z⟩ := choose w u g
  obtain ⟨s,t⟩ := mem_boundary.mp i
  refine t (c e (mem_allowed.mpr ?_) s)
  simp only [Tight,update,shift,s,t,if_true,if_false,add_zero,z,slack]
  abel

variable [IsOrderedAddMonoid W]

theorem alpha_pos (f : Feasible w u) (c : Stuck w u D) (g : D.T.card < D.S.card) :
    0 < alpha w u D := by
  obtain ⟨e,i,z⟩ := choose w u g
  obtain ⟨s,t⟩ := mem_boundary.mp i
  rw [z,slack,sub_pos]
  exact lt_of_le_of_ne (f _ _) (fun b => t (c _ (mem_allowed.mpr b.symm) s))

theorem feasible_update (f : Feasible w u) (c : Stuck w u D) (g : D.T.card < D.S.card) :
    Feasible w (update w u D) := by
  intro i j
  have z := alpha_pos f c g
  by_cases s : i ∈ D.S
  · by_cases t : j ∈ D.T
    · simp only [update,shift,s,t,if_true]
      exact (f i j).trans_eq (by abel)
    have h := alpha_le w u ((mem_boundary (D := D) (e := (i,j))).mpr ⟨s,t⟩)
    simp only [update,shift,s,t,if_true,if_false,add_zero,sub_add_eq_add_sub]
    exact le_sub_iff_add_le'.mpr (le_sub_iff_add_le.mp h)
  by_cases t : j ∈ D.T
  · simp only [update,shift,s,t,if_true,if_false,sub_zero,← add_assoc]
    exact (f i j).trans (le_add_of_nonneg_right z.le)
  simpa [update,shift,s,t] using f i j

omit [LinearOrder W] [IsOrderedAddMonoid W] in
theorem shift_total (u : Label n W) (a : W) (d : D.S.card = D.T.card + 1) :
    total (shift u D a) = total u - a := by
  simp only [total,shift,sum_sub_distrib,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,d,add_smul,one_smul]
  abel

end Xu.Assignment
