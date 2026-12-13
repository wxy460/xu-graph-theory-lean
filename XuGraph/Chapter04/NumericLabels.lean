import XuGraph.Chapter04.FlowIterations

namespace Xu.Marking
variable {V E R : Type*} [LinearOrder R] [Zero R] [Add R] [Sub R]

structure Arithmetic (φ : R → ℝ) : Prop where
  order : StrictMono φ
  zero : φ 0 = 0
  plus : ∀ u v, φ (u+v) = φ u + φ v
  minus : ∀ u v, φ v ≤ φ u → φ (u-v) = φ u - φ v

theorem nat_arithmetic : Arithmetic (Nat.cast : ℕ → ℝ) where
  order := Nat.strictMono_cast
  zero := Nat.cast_zero
  plus := Nat.cast_add
  minus := fun _ _ h => Nat.cast_sub (Nat.cast_le.mp h)

theorem rat_arithmetic : Arithmetic (Rat.cast : ℚ → ℝ) where
  order := Rat.cast_strictMono
  zero := Rat.cast_zero
  plus := Rat.cast_add
  minus := fun _ _ _ => Rat.cast_sub _ _

def slack (c f : E → R) (a : E × Bool) := if a.2 then f a.1 else c a.1 - f a.1

def positive (c f : E → R) (a : E × Bool) := decide (0 < slack c f a)

def amount (c f : E → R) : List (E × Bool) → R
  | [] => 0
  | a :: L => L.foldl (fun v b => min v (slack c f b)) (slack c f a)

def adjust [DecidableEq E] (f : E → R) (L : List (E × Bool)) (b : R) (e : E) :=
  f e + (if (e,false) ∈ L then b else 0) - (if (e,true) ∈ L then b else 0)

def revise [DecidableEq E] (c f : E → R) (L : List (E × Bool)) :=
  adjust f L (amount c f L)

def labels [Fintype V] [DecidableEq V] (D : DGraph V E) (s t : V)
    (out : V → List (E × Bool)) (c f : E → R) :=
  LabelQueue.seek D.paired (positive c f) out s t

variable {N : CapacityNetwork V E} {φ : R → ℝ} {c f : E → R}

theorem slack_cast (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e) (h : N.Bounded (φ ∘ f))
    (i : E × Bool) : φ (slack c f i) = N.residual (φ ∘ f) i := by
  rcases i with ⟨e,_|_⟩
  · change φ (c e - f e) = N.weight e - φ (f e)
    rw [a.minus _ _ (by rw [u];exact (h e).2),u]
  rfl

theorem agrees (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e) (h : N.Bounded (φ ∘ f)) :
    N.LabelsFor (φ ∘ f) (positive c f) := by
  intro i
  rw [positive,decide_eq_true_eq,← slack_cast a u h,← a.order.lt_iff_lt (a := 0),a.zero]

theorem fold_bound (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e) (h : N.Bounded (φ ∘ f))
    (r : ℝ) (b : R) (L : List (E × Bool)) :
    r ≤ φ (L.foldl (fun v i => min v (slack c f i)) b) ↔
    r ≤ φ b ∧ ∀ i ∈ L, r ≤ N.residual (φ ∘ f) i := by
  induction L generalizing b with
  | nil => simp
  | cons e L ih =>
    rw [List.foldl_cons,ih,a.order.monotone.map_min,le_min_iff,slack_cast a u h]
    simp [and_assoc]

theorem amount_cast (a : Arithmetic φ) (u : ∀ e, φ (c e) = N.weight e) (h : N.Bounded (φ ∘ f))
    (p : N.Route) : φ (amount c f p.edges) = N.bottleneck (φ ∘ f) p := by
  have r (x : ℝ) : x ≤ φ (amount c f p.edges) ↔ ∀ i ∈ p.edges, x ≤ N.residual (φ ∘ f) i := by
    have m := N.route_nonempty p
    cases t : p.edges with
    | nil => simp [t] at m
    | cons e l =>
      rw [amount,fold_bound a u h,slack_cast a u h]
      simp
  obtain ⟨i,m,b⟩ := N.bottleneck_attained (φ ∘ f) p
  exact le_antisymm (((r _).mp le_rfl i m).trans b.le) ((r _).mpr (N.bottleneck_le _ p))

theorem revision_cast [Fintype E] [DecidableEq V] [DecidableEq E] (a : Arithmetic φ)
    (u : ∀ e, φ (c e) = N.weight e) (h : N.Flow (φ ∘ f)) {p : N.Route}
    (s : N.Augmenting (φ ∘ f) p) :
    φ ∘ revise c f p.edges = N.augment (φ ∘ f) p := by
  funext e
  have t : 0 ≤ N.augment (φ ∘ f) p e := ((N.augmented h s).1.1 e).1
  have r := amount_cast a u h.1 p
  have eq :
      φ (f e + if (e,false) ∈ p.edges then amount c f p.edges else 0) -
        φ (if (e,true) ∈ p.edges then amount c f p.edges else 0) = N.augment (φ ∘ f) p e := by
    simp only [a.plus,apply_ite φ,a.zero,r,CapacityNetwork.augment,CapacityNetwork.adjust,
      List.mem_toFinset,Function.comp_apply]
  exact (a.minus _ _ (sub_nonneg.mp (t.trans eq.ge))).trans eq

end Xu.Marking
