import XuGraph.Chapter04.TightArcs

namespace Xu.CostNetwork
open Finset
variable {V E : Type*} (C : CostNetwork V E) {δ : ℝ} {f : E → ℝ}

theorem finite_gap {X : Type*} [Fintype X] [Nonempty X] (b : X → ℝ) (m : X → ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, b i < b j → b i + m i * δ < b j + m j * δ := by
  let d := fun t : X × X =>
    if b t.1 < b t.2 then (b t.2 - b t.1) / ((m t.1 : ℝ) + 1) else 1
  have pos (t) : 0 < d t := by
    unfold d
    split
    · apply div_pos (sub_pos.mpr ‹_›);positivity
    exact one_pos
  obtain ⟨_,⟨t,rfl⟩,l⟩ := (Set.finite_range d).exists_minimal (Set.range_nonempty d)
  refine ⟨d t,pos t,fun i j k => ?_⟩
  have r : d t ≤ d (i,j) := le_of_not_gt (fun u => u.not_ge (l ⟨_,rfl⟩ u.le))
  have z : d (i,j) = (b j - b i) / ((m i : ℝ) + 1) := if_pos k
  rw [z,le_div_iff₀ (by positivity)] at r
  linarith [pos t,mul_nonneg (Nat.cast_nonneg (α := ℝ) (m j)) (pos t).le]

def PreservesOrder (δ : ℝ) := 0 < δ ∧
  ∀ p q : C.net.Route, p.Trail → q.Trail → C.charge p < C.charge q →
    p.pathWeight (C.shifted δ) < q.pathWeight (C.shifted δ)

theorem small_shift [Fintype E] : ∃ δ, C.PreservesOrder δ := by
  classical
  obtain ⟨δ,t,m⟩ := finite_gap (fun s : Finset (E × Bool) => ∑ i ∈ s, C.rate i) Finset.card
  refine ⟨δ,t,fun p q u v l => ?_⟩
  have z := m p.edges.toFinset q.edges.toFinset
  rw [List.toFinset_card_of_nodup u,List.toFinset_card_of_nodup v,List.sum_toFinset _ u,
    List.sum_toFinset _ v] at z
  rw [C.shift_weight,C.shift_weight]
  exact z l

def FirstBest (f : E → ℝ) (p : C.net.Route) :=
  p.Simple ∧ C.Shortest f p ∧
    ∀ q : C.net.Route, q.Simple → C.net.graph.paired.Allowed (C.available f) q →
      C.charge q = C.charge p → p.length ≤ q.length

def ShiftBest (δ : ℝ) (f : E → ℝ) (p : C.net.Route) :=
  p.Simple ∧ C.net.graph.paired.Allowed (C.available f) p ∧
    ∀ q : C.net.Route, q.Simple → C.net.graph.paired.Allowed (C.available f) q →
      p.pathWeight (C.shifted δ) ≤ q.pathWeight (C.shifted δ)

theorem best_shift {p : C.net.Route} (d : C.PreservesOrder δ) (b : C.FirstBest f p) :
    C.ShiftBest δ f p := by
  refine ⟨b.1,b.2.1.1,fun q t a => ?_⟩
  rcases (b.2.1.2 q a).eq_or_lt with e|e
  · rw [C.shift_weight,C.shift_weight,e]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (b.2.2 q t a e.symm)) d.1.le) _
  exact (d.2 _ _ (p.simple_path C.net.graph.paired.compatible b.1).1
    (q.simple_path C.net.graph.paired.compatible t).1 e).le

variable [Fintype E] [DecidableEq E] [DecidableEq V] [Fintype V]

theorem shift_conservative (d : 0 ≤ δ) (h : C.Cheapest f) :
    C.net.graph.paired.Conservative (C.available f) (C.shifted δ) := by
  intro z q a t
  have r := C.net.graph.paired.conservative_of_no_negative _ _
    ((C.cheapest_iff_no_negative h.1).mp h) q a t
  rw [C.shift_weight]
  exact add_nonneg r (mul_nonneg (Nat.cast_nonneg _) d)

theorem choose_first (h : C.Cheapest f) (u : C.net.Augmentable f) :
    ∃ p, C.FirstBest f p := by
  classical
  obtain ⟨p,a,b,_⟩ := C.shortest_exists h u
  let L := fun n => ∃ p : C.net.Route, p.Simple ∧ C.Shortest f p ∧ p.length = n
  have e : ∃ n, L n := ⟨_,p,a,b,rfl⟩
  obtain ⟨q,t,s,z⟩ := Nat.find_spec e
  refine ⟨q,t,s,fun r v i l => ?_⟩
  rw [z]
  exact Nat.find_min' e ⟨r,v,⟨i,fun w j => l ▸ s.2 w j⟩,rfl⟩

end Xu.CostNetwork
