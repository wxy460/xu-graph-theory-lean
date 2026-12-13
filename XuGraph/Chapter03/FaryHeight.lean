import XuGraph.Chapter03.FaryLines

namespace Xu.Fary
open Set
noncomputable section
variable {V : Type*} {P : V → ℂ} {S : Set V} {z t : ℂ} {a b c v : V}

def Horizontal (P : V → ℂ) (S : Set V) :=
  ∀ ⦃a⦄, a ∈ S → ∀ ⦃b⦄, b ∈ S → (P a).re = (P b).re → a = b

structure Above (P : V → ℂ) (S : Set V) (z : ℂ) : Prop where
  high : ∀ v ∈ S, level 0 (P v) < level 0 z
  pair : ∀ a ∈ S, ∀ b ∈ S, ∃ m, level m (P a) = level m (P b) ∧ level m (P a) < level m z
  lift : ∀ a b v, Sees (P a) (P b) (P v) →
    ∃ m, Bounds (P a) (P b) (P v) m ∧ level m (P v) < level m z

theorem ceiling {T : Type*} [Finite T] (f : T → ℝ) : ∃ y, ∀ i, f i < y := by
  obtain ⟨y,h⟩ := (Set.finite_range f).bddAbove
  exact ⟨y+1,fun i => lt_of_le_of_lt (h (Set.mem_range_self i)) (by linarith)⟩

theorem Horizontal.above [Finite V] (h : Horizontal P S) (x : ℝ) :
    ∃ z : ℂ, z.re = x ∧ Above P S z := by
  have t (a b : V) : ∃ m, a ∈ S → b ∈ S → level m (P a) = level m (P b) := by
    by_cases i : (P a).re = (P b).re
    · exact ⟨0,fun u v => by rw [h u v i]⟩
    obtain ⟨m,j⟩ := level_eq i
    exact ⟨m,fun _ _ => j⟩
  have s (a b v : V) : ∃ m, Sees (P a) (P b) (P v) → Bounds (P a) (P b) (P v) m := by
    by_cases w : Sees (P a) (P b) (P v)
    · obtain ⟨m,r⟩ := w
      exact ⟨m,fun _ => r⟩
    exact ⟨0,fun u => (w u).elim⟩
  choose d D using t
  choose f F using s
  obtain ⟨i,u⟩ := ceiling (fun a => level 0 (P a))
  obtain ⟨j,k⟩ := ceiling (fun a : V × V => level (d a.1 a.2) (P a.1) - d a.1 a.2 * x)
  obtain ⟨l,p⟩ := ceiling (fun a : V × V × V =>
    level (f a.1 a.2.1 a.2.2) (P a.2.2) - f a.1 a.2.1 a.2.2 * x)
  let y := max i (max j l)
  have i1 : i ≤ y := le_max_left _ _
  have j1 : j ≤ y := le_trans (le_max_left _ _) (le_max_right _ _)
  have l1 : l ≤ y := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨⟨x,y⟩,rfl,⟨fun v _ => ?_,fun a m b n => ⟨_,D a b m n,?_⟩,
    fun a b v t => ⟨_,F a b v t,?_⟩⟩⟩
  · simpa [level] using (u v).trans_le i1
  · exact sub_lt_iff_lt_add.mp ((k (a,b)).trans_le j1)
  exact sub_lt_iff_lt_add.mp ((p (a,b,v)).trans_le l1)

theorem Above.apart (w : Above P S z) (h : Inside (P v) z t)
    (g : Inside (P a) (P b) t) (q : Sees (P a) (P b) (P v)) : False := by
  obtain ⟨m,k,r⟩ := w.lift a b v q
  exact (h.rises r).not_ge (g.le k.1 k.2)

theorem Above.avoid (w : Above P S z)
    (i : v ∈ S) (j : a ∈ S) (h : Inside (P v) z (P a)) : False := by
  obtain ⟨m,e,g⟩ := w.pair _ i _ j
  exact (h.rises g).ne e

theorem Above.no_old (w : Above P S z) (i : a ∈ S) (j : b ∈ S) :
    ¬Inside (P a) (P b) z := by
  intro h
  rcases le_total (level 0 (P a)) (level 0 (P b)) with k|k
  · exact (w.high _ j).not_ge (h.le k le_rfl)
  exact (w.high _ i).not_ge (h.le le_rfl k)

theorem Above.unique (w : Above P S z) (u : Horizontal P S)
    (i : a ∈ S) (j : b ∈ S) (h : Inside (P a) z t) (g : Inside (P b) z t) : a = b := by
  obtain ⟨m,v,r⟩ := w.pair _ i _ j
  exact u i j (congrArg Complex.re (h.new_edges g v r))

end
end Xu.Fary
