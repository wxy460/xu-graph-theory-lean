import XuGraph.Chapter02.OutTreeDegrees

namespace Xu.DepthTree
open Finset
variable {V E : Type*} {G : UGraph V E} {r x y z : V} {p : V → V} {d : V → ℕ}

def Levels (G : UGraph V E) (r : V) (p : V → V) (d : V → ℕ) :=
  d r = 0 ∧ ∀ v, v ≠ r → G.Adj (p v) v ∧ d v = d (p v) + 1

def Child (r : V) (p : V → V) (a b : V) := b ≠ r ∧ p b = a

abbrev Anc (r : V) (p : V → V) := Relation.ReflTransGen (Child r p)

theorem rooted (G : UGraph V E) (r : V) (c : G.Connected) :
    ∃ p d, Levels G r p d := by
  choose q a using fun v => Chain.realized (Chain.of_reach (R := G.step) (c v r))
  let d := fun v => (q v).length
  have step (v : V) : ∃ u, v ≠ r → G.Adj u v ∧ d v = d u + 1 := by
    have h : ∃ l : G.Walk v r, l.length = d v := ⟨q v,rfl⟩
    obtain ⟨l,t⟩ := h
    cases l with
    | nil => exact ⟨r,fun n => (n rfl).elim⟩
    | @cons v u r e b l =>
      refine ⟨u,fun _ => ⟨G.adj_symm ⟨e,b⟩,?_⟩⟩
      have le : d u ≤ l.length := ENat.coe_le_coe.mp ((a u).trans_le l.distance_le)
      have ge : d v ≤ d u + 1 := ENat.coe_le_coe.mp
        ((a v).trans_le (Chain.distance_le (.cons e b (q u))))
      change l.length + 1 = d v at t
      omega
  choose p hp using step
  exact ⟨p,d,by simpa [d] using ((a r).trans (Chain.distance_self _ _)),hp⟩

theorem Levels.rise (h : Levels G r p d) (a : Child r p x y) : d y = d x + 1 := by
  rw [← a.2]
  exact (h.2 y a.1).2

theorem Levels.above (h : Levels G r p d) (a : Anc r p x y) : d x ≤ d y := by
  induction a with
  | refl => exact le_rfl
  | tail _ b ih => rw [h.rise b];omega

theorem Levels.strict (h : Levels G r p d) (a : Anc r p x y) (ne : x ≠ y) : d x < d y := by
  cases a with
  | refl => exact (ne rfl).elim
  | tail t b => exact (h.rise b).symm ▸ Nat.lt_succ_of_le (h.above t)

theorem Levels.induct (h : Levels G r p d) {P : V → Prop} (root : P r)
    (step : ∀ v, v ≠ r → P (p v) → P v) (v : V) : P v := by
  suffices ∀ k : ℕ, ∀ w, d w = k → P w from this _ v rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w eq
    by_cases e : w = r
    · exact e.symm ▸ root
    have lt : d (p w) < k := by have := (h.2 w e).2;omega
    exact step w e (ih _ lt _ rfl)

theorem Levels.from_root (h : Levels G r p d) (v : V) : Anc r p r v :=
  h.induct (P := Anc r p r) .refl (fun _ n a => a.tail ⟨n,rfl⟩) v

theorem Levels.unique (h : Levels G r p d) {f : V → ℕ} (g : Levels G r p f) : d = f := by
  funext v
  exact h.induct (P := fun w => d w = f w) (h.1.trans g.1.symm) (fun w n eq => by
    dsimp only at eq ⊢
    rw [(h.2 w n).2,(g.2 w n).2,eq]) v

theorem maximal [Fintype V] (G : UGraph V E) (r : V) (c : G.Connected) :
    ∃ p d, Levels G r p d ∧ ∀ q f, Levels G r q f → ∑ v, f v ≤ ∑ v, d v := by
  classical
  let P := univ.filter fun p => ∃ d, Levels G r p d
  obtain ⟨p,d,h⟩ := rooted G r c
  have ne : P.Nonempty := ⟨p,mem_filter.mpr ⟨mem_univ _,d,h⟩⟩
  let depth := fun p => if a : ∃ d, Levels G r p d then a.choose else fun _ => 0
  have valid (q : V → V) (m : q ∈ P) : Levels G r q (depth q) := by
    have b := (mem_filter.mp m).2
    rw [show depth q = b.choose from dif_pos b]
    exact b.choose_spec
  obtain ⟨q,m,b⟩ := exists_max_image P (fun f => ∑ v, depth f v) ne
  refine ⟨q,depth q,valid q m,fun u f t => ?_⟩
  have n : u ∈ P := mem_filter.mpr ⟨mem_univ _,f,t⟩
  rw [t.unique (valid u n)]
  exact b u n

theorem no_cross [Fintype V] (h : Levels G r p d)
    (maximality : ∀ q f, Levels G r q f → ∑ v, f v ≤ ∑ v, d v)
    (edge : G.Adj x y) (le : d x ≤ d y) : Anc r p x y := by
  classical
  by_contra n
  have yr : ¬ Anc r p x r := fun a => n (a.trans (h.from_root y))
  let q := fun v => if v = x then y else p v
  let f := fun v => if Anc r p x v then d v + (d y + 1 - d x) else d v
  have ok : Levels G r q f := by
    refine ⟨by simp [f,yr,h.1],fun v vr => ?_⟩
    by_cases e : v = x
    · subst v
      refine ⟨by simpa [q] using G.adj_symm edge,?_⟩
      simp only [q,f,if_pos (rfl : x = x),if_pos (show Anc r p x x from .refl),if_neg n]
      omega
    have iff : Anc r p x v ↔ Anc r p x (p v) := by
      constructor
      · intro a
        cases a with
        | refl => exact (e rfl).elim
        | tail t b => rw [b.2];exact t
      exact fun a => a.tail ⟨vr,rfl⟩
    obtain ⟨adj,eq⟩ := h.2 v vr
    refine ⟨by simpa [q,e] using adj,?_⟩
    simp only [q,if_neg e,f,iff]
    split <;> omega
  apply not_lt_of_ge (maximality q f ok)
  apply sum_lt_sum
  · intro v _
    unfold f
    split <;> omega
  refine ⟨x,mem_univ _,?_⟩
  rw [show f x = _ from if_pos (show Anc r p x x from .refl)]
  omega

end Xu.DepthTree
