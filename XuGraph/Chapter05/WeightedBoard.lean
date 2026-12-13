import XuGraph.Chapter05.HungarianCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel

namespace Xu.Assignment
open Finset
variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Board (n : ℕ) (W : Type*) := Fin n → Fin n → W

structure Label (n : ℕ) (W : Type*) where
  x : Fin n → W
  y : Fin n → W

abbrev net (n : ℕ) [NeZero n] : UGraph (Fin n ⊕ Fin n) (Edge n) :=
  Ports.graph Prod.fst Prod.snd

def diagonal (p : Fin n → Fin n) : Finset (Edge n) :=
  univ.image fun i => (i,p i)

def IsDiagonal (p : Fin n → Fin n) := Function.Bijective p

theorem mem_diagonal {p : Fin n → Fin n} {e : Edge n} :
    e ∈ diagonal p ↔ p e.1 = e.2 := by
  rcases e with ⟨i,j⟩
  simp [diagonal]

section
variable [NeZero n] {M : Finset (Edge n)}

def Perfect (M : Finset (Edge n)) := (net n).PerfectMatching (↑M)

theorem perfect_iff : Perfect M ↔ (net n).FreeEdges (↑M) ∧ M.card = n := by
  constructor
  · intro h
    have t := UGraph.PerfectMatching.count h
    rw [Set.ncard_coe_finset,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin] at t
    exact ⟨h.1.free,by omega⟩
  rintro ⟨h,z⟩
  have p : 0 < M.card := z.symm ▸ NeZero.pos n
  apply (h.matching (Ports.sides Prod.fst Prod.snd).no_loops
    (coe_nonempty.mpr (card_pos.mp p))).perfect_iff.mpr
  rw [Set.ncard_coe_finset,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,z,two_mul]

theorem diagonal_iff {p : Fin n → Fin n} :
    Perfect (diagonal p) ↔ IsDiagonal p := by
  have c : (diagonal p).card = n := by
    rw [diagonal,card_image_of_injective _ (fun i j h => congrArg Prod.fst h),card_univ,
      Fintype.card_fin]
  rw [perfect_iff,Ports.free,c,IsDiagonal,← Finite.injective_iff_bijective,and_iff_left rfl]
  constructor
  · rintro ⟨_,j⟩ i k t
    exact congrArg Prod.fst (j (show (i,p i) ∈ diagonal p from mem_diagonal.mpr rfl)
      (show (k,p k) ∈ diagonal p from mem_diagonal.mpr rfl) t)
  intro h
  constructor
  · intro e i f j t
    exact Prod.ext t (((mem_diagonal.mp i).symm.trans (congrArg p t)).trans (mem_diagonal.mp j))
  intro e i f j t
  exact Prod.ext (h (((mem_diagonal.mp i).trans t).trans (mem_diagonal.mp j).symm)) t

theorem Perfect.rep (h : Perfect M) : ∃ p, IsDiagonal p ∧ M = diagonal p := by
  have z := (Ports.perfect Prod.fst Prod.snd _).mp h
  choose a t using fun i => (z.1 i).exists
  let p (i) := (a i).2
  have eq : M = diagonal p := by
    ext e
    rw [mem_diagonal]
    constructor
    · intro m
      exact congrArg Prod.snd ((z.1 e.1).unique (t e.1) ⟨m,rfl⟩)
    intro u
    have w : a e.1 = e := Prod.ext (t e.1).2 u
    exact w ▸ (show a e.1 ∈ M from (t e.1).1)
  exact ⟨p,diagonal_iff.mp (eq ▸ h),eq⟩

end

variable {W : Type*} {M N : Finset (Edge n)} {w : Board n W} {u : Label n W}

def weight [AddCommMonoid W] (w : Board n W) (M : Finset (Edge n)) :=
  ∑ e ∈ M, w e.1 e.2

def MaxWeight [NeZero n] [AddCommMonoid W] [LE W] (w : Board n W) (M : Finset (Edge n)) :=
  Perfect M ∧ ∀ N, Perfect N → weight w N ≤ weight w M

def MinWeight [NeZero n] [AddCommMonoid W] [LE W] (w : Board n W) (M : Finset (Edge n)) :=
  Perfect M ∧ ∀ N, Perfect N → weight w M ≤ weight w N

def Optimal [AddCommMonoid W] [LE W] (w : Board n W) (p : Fin n → Fin n) :=
  IsDiagonal p ∧ ∀ f, IsDiagonal f → (∑ i, w i (f i)) ≤ ∑ i, w i (p i)

def Feasible [Add W] [LE W] (w : Board n W) (u : Label n W) :=
  ∀ i j, w i j ≤ u.x i + u.y j

def Tight [Add W] (w : Board n W) (u : Label n W) (e : Edge n) :=
  u.x e.1 + u.y e.2 = w e.1 e.2

def total [AddCommMonoid W] (u : Label n W) := (∑ i, u.x i) + ∑ j, u.y j

def trivial [NeZero n] [LinearOrder W] [Zero W] (w : Board n W) : Label n W :=
  ⟨fun i => univ.sup' univ_nonempty (w i),fun _ => 0⟩

def transform [Sub W] (a : W) (w : Board n W) : Board n W := fun i j => a - w i j

theorem diagonal_weight [AddCommMonoid W] (w : Board n W) (p : Fin n → Fin n) :
    weight w (diagonal p) = ∑ i, w i (p i) := by
  rw [weight,diagonal,sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]

theorem optimum_iff [NeZero n] [AddCommMonoid W] [LE W] {p : Fin n → Fin n} :
    Optimal w p ↔ MaxWeight w (diagonal p) := by
  constructor
  · rintro ⟨h,d⟩
    refine ⟨diagonal_iff.mpr h,fun N k => ?_⟩
    obtain ⟨q,t,rfl⟩ := k.rep
    rw [diagonal_weight,diagonal_weight]
    exact d q t
  rintro ⟨h,k⟩
  refine ⟨diagonal_iff.mp h,fun q d => ?_⟩
  simpa only [diagonal_weight] using k _ (diagonal_iff.mpr d)

end Xu.Assignment
