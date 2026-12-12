import XuGraph.Chapter03.PlaneLog

namespace Xu.PlaneLog
open Set Metric
noncomputable section

def jump (x t : ℝ) : ℂ := if x ≤ t then period else 0

theorem separate_heights {A B : Set ℝ} (a : IsCompact A) (b : IsCompact B) (d : Disjoint A B)
    (P : (ℝ → ℂ) → Prop) (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (sub : ∀ f g, P f → P g → P (f-g)) (step : ∀ x, x ∉ A ∪ B → P (jump x)) :
    ∃ f, P f ∧ (∀ x ∈ A, f x = period) ∧ ∀ x ∈ B, f x = 0 := by
  obtain ⟨r,cover⟩ := (a.union b).isBounded.subset_ball 0
  set M := |r| + 1
  have pos : 0 < M := by dsimp [M]; positivity
  have h : -M ≤ M := by linarith
  have bounds : ∀ t ∈ A ∪ B, -M < t ∧ t < M := by
    intro t l
    have q := mem_ball.mp (cover l)
    rw [dist_zero_right,Real.norm_eq_abs] at q
    exact abs_lt.mp (q.trans (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  let c (k : ℂ) : Set (Icc (-M) M) :=
    {x | ((x : ℝ) ∈ A → k = period) ∧ ((x : ℝ) ∈ B → k = 0) ∧ (k = 0 ∨ k = period)}
  have o : ∀ k, IsOpen (c k) := by
    intro k
    by_cases z : k = 0
    · have e : c k = Subtype.val ⁻¹' Aᶜ := by
        ext x
        simp [c,z,Ne.symm period_ne]
      rw [e];exact a.isClosed.isOpen_compl.preimage continuous_subtype_val
    by_cases t : k = period
    · have e : c k = Subtype.val ⁻¹' Bᶜ := by
        ext x
        simp [c,t,period_ne]
      rw [e];exact b.isClosed.isOpen_compl.preimage continuous_subtype_val
    rw [show c k = ∅ by ext x;simp [c,t,z]]
    exact isOpen_empty
  have all : univ ⊆ ⋃ k, c k := by
    intro x _
    apply mem_iUnion.mpr
    by_cases z : (x : ℝ) ∈ A
    · exact ⟨period,fun _ => rfl,fun u => (Set.disjoint_left.mp d z u).elim,Or.inr rfl⟩
    exact ⟨0,fun u => (z u).elim,fun _ => rfl,Or.inl rfl⟩
  obtain ⟨t,lo,mono,⟨N,hi⟩,small⟩ := exists_monotone_Icc_subset_open_cover_Icc h o all
  have extend (x y : ℝ) (xy : x ≤ y) (p q : ℂ) (hp : p = 0 ∨ p = period)
      (hq : q = 0 ∨ q = period) (f : ℝ → ℂ) (pf : P f) (tail : ∀ z ≥ x, f z = p)
      (old : ∀ z ≤ x, (z ∈ A → f z = period) ∧ (z ∈ B → f z = 0))
      (next : ∀ z ∈ Icc x y, (z ∈ A → q = period) ∧ (z ∈ B → q = 0)) :
      ∃ g, P g ∧ (∀ z ≥ y, g z = q) ∧
      ∀ z ≤ y, (z ∈ A → g z = period) ∧ (z ∈ B → g z = 0) := by
    have choose : ∃ g, P g ∧ (∀ z < x, g z = f z) ∧ ∀ z ≥ x, g z = q := by
      by_cases e : p = q
      · exact ⟨f,pf,fun _ _ => rfl,fun z u => (tail z u).trans e⟩
      have miss : x ∉ A ∪ B := by
        have u := old x le_rfl
        have v := next x ⟨le_rfl,xy⟩
        rw [tail x le_rfl] at u
        exact fun m => e (m.elim (fun w => (u.1 w).trans (v.1 w).symm)
          (fun w => (u.2 w).trans (v.2 w).symm))
      have j := step x miss
      rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
      · exact (e rfl).elim
      · exact ⟨_,add _ _ pf j,fun z u => by simp [jump,not_le.mpr u],
          fun z u => by simp [jump,u,tail z u]⟩
      · exact ⟨_,sub _ _ pf j,fun z u => by simp [jump,not_le.mpr u],
          fun z u => by simp [jump,u,tail z u]⟩
      exact (e rfl).elim
    obtain ⟨g,pg,r,s⟩ := choose
    refine ⟨g,pg,fun z u => s z (xy.trans u),fun z u => ?_⟩
    rcases lt_or_ge z x with l|l
    · rw [r z l];exact old z l.le
    rw [s z l];exact next z ⟨l,u⟩
  have build (n : ℕ) : ∃ f, P f ∧ (∃ p, (p = 0 ∨ p = period) ∧ ∀ z ≥ (t n : ℝ), f z = p) ∧
      ∀ z ≤ (t n : ℝ), (z ∈ A → f z = period) ∧ (z ∈ B → f z = 0) := by
    induction n with
    | zero =>
      rw [lo]
      exact ⟨0,zero,⟨0,Or.inl rfl,fun _ _ => rfl⟩,fun z u =>
        ⟨fun l => ((bounds z (.inl l)).1.not_ge u).elim,fun _ => rfl⟩⟩
    | succ n ih =>
      obtain ⟨f,pf,⟨p,hp,tail⟩,old⟩ := ih
      obtain ⟨q,hq⟩ := small n
      have xy : t n ≤ t (n+1) := mono n.le_succ
      have m := (hq (left_mem_Icc.mpr xy)).2.2
      obtain ⟨g,pg,s,u⟩ := extend _ (t (n+1)) xy p q hp m f pf tail old (by
        intro z j
        have v := hq (show (⟨z,(Icc_subset_Icc (t n).property.1 (t (n+1)).property.2 j)⟩ :
          Icc (-M) M) ∈ Icc (t n) (t (n+1)) from ⟨j.1,j.2⟩)
        exact ⟨v.1,v.2.1⟩)
      exact ⟨g,pg,⟨q,m,s⟩,u⟩
  obtain ⟨f,pf,_,l⟩ := build N
  rw [hi N le_rfl] at l
  exact ⟨f,pf,fun z m => (l z (bounds z (.inl m)).2.le).1 m,
    fun z m => (l z (bounds z (.inr m)).2.le).2 m⟩

end
end Xu.PlaneLog
