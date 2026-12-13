import XuGraph.Chapter06.Vizing

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E W F : Type*} {G : UGraph V E} {k m r : ℕ} {x y z : V} {e f : E} {c : E → Fin k}
open Alternation
variable {S T : Set E} {i j : Fin k} {a b : V} {p : G.Walk a b}
variable {g : E} {u v w : V} {d : E → Fin k} {U : Set V}

structure VizingFan (G : UGraph V E) (S : Set E) (c : E → Fin k) (x : V)
    (a : ℕ → E) (v : ℕ → V) (n : ℕ) : Prop where
  atLeast : 1 ≤ n
  inside : ∀ t ≤ n, a t ∈ S
  ends : ∀ t ≤ n, G.ends (a t) = s(x,v t)
  fresh : ∀ r t, r < t → t ≤ n → v r ≠ v t
  proper : G.EdgeProper (S \ {a 0}) c
  miss : ∀ t < n, G.Missing (S \ {a 0}) c (v t) (c (a (t+1)))

namespace VizingFan
variable {a : ℕ → E} {v : ℕ → V} {n t : ℕ}

noncomputable def rotate (c : E → Fin k) (a : ℕ → E) : ℕ → E → Fin k
  | 0 => c
  | t+1 => paintEdge (rotate c a t) (a t) (c (a (t+1)))

theorem same (a : ℕ → E) (c : E → Fin k) (q : ∀ i < t, e ≠ a i) :
    rotate c a t e = c e := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rotate,paintEdge,if_neg (q t (by omega))]
    exact ih fun i u => q i (by omega)

theorem distinct (h : G.VizingFan S c x a v n) (r : m < t) (u : t ≤ n) : a m ≠ a t := by
  intro j
  have p := (h.ends m (by omega)).symm.trans ((congrArg G.ends j).trans (h.ends t u))
  simp at p
  exact h.fresh m t r u (p.elim id fun k => k.2.trans k.1)

theorem colors (h : G.VizingFan S c x a v n) (u : t ≤ n) (p : m < t) :
    rotate c a t (a m) = c (a (m+1)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [rotate,paintEdge]
    by_cases d : m = t
    · subst m; rw [if_pos rfl]
    rw [if_neg (h.distinct (by omega) (by omega))]
    exact ih (by omega) (by omega)

theorem valid (h : G.VizingFan S c x a v n) (l : G.Loopless) (u : t ≤ n) :
    G.EdgeProper (S \ {a t}) (rotate c a t) := by
  induction t with
  | zero => exact h.proper
  | succ t ih =>
    have b : rotate c a t (a (t+1)) = c (a (t+1)) :=
      same a c fun r i => (h.distinct (by omega) u).symm
    have m : G.Missing (S \ {a t}) (rotate c a t) (v t) (rotate c a t (a (t+1))) := by
      rw [b]
      intro f q z
      have i (r : ℕ) (n : r < t) : f ≠ a r := by
        rintro rfl
        have d := (l.ne ⟨a t,h.ends t (by omega)⟩).symm
        have p := (h.fresh r t n (by omega)).symm
        simp [Inc,h.ends r (by omega),d,p] at z
      have e : f ≠ a 0 := by
        by_cases d : t = 0
        · subst t; exact q.2
        exact i 0 (by omega)
      rw [same a c i]
      exact h.miss _ u ⟨q.1,e⟩ z
    have j := (ih (by omega)).shift (h.ends t (by omega)) (h.ends (t+1) u)
      (h.distinct (by omega) u) (h.inside _ u) m
    rwa [rotate,← b]

theorem reached (h : G.VizingFan S c x a v n) (u : t ≤ n) :
    G.FanReach S (a 0) c x (v 0) (v t) := by
  induction t with
  | zero => exact .refl
  | succ t ih =>
    exact Relation.ReflTransGen.tail (ih (by omega))
      ⟨a (t+1),⟨h.inside _ u,(h.distinct (Nat.succ_pos t) u).symm⟩,h.ends _ u,h.miss _ u⟩

theorem disjoint (h : G.VizingFan S c x a v n) (l : G.Loopless)
    (o : ¬∃ d : E → Fin k, G.EdgeProper S d) (u : t ≤ n)
    (b : G.Missing (S \ {a 0}) c x i) : ¬ G.Missing (S \ {a 0}) c (v t) i :=
  (show G.EdgeObstacle S (a 0) c x (v 0) from
    ⟨l,h.inside 0 (by omega),h.ends 0 (by omega),h.proper,o⟩).disjoint_center (h.reached u) b

theorem pairwise [Fintype E] [Fintype V] [DecidableEq V]
    (h : G.VizingFan S c x a v n) (l : G.Loopless)
    (o : ¬∃ d : E → Fin k, G.EdgeProper S d) (k₀ : G.maxDegree ≤ k)
    (r : m < t) (u : t ≤ n) (b : G.Missing (S \ {a 0}) c (v m) i) :
    ¬ G.Missing (S \ {a 0}) c (v t) i := by
  have w : G.EdgeObstacle S (a 0) c x (v 0) :=
    ⟨l,h.inside 0 (by omega),h.ends 0 (by omega),h.proper,o⟩
  obtain ⟨_,j⟩ := w.enough k₀ (v := x) (by simp [Inc,w.ends])
  exact fun p => h.fresh m t r u
    (w.disjoint_leaves j (h.reached (by omega)) (h.reached u) b p)

end VizingFan

end Xu.UGraph
