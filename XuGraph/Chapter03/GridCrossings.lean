import XuGraph.Chapter03.CrossingBounds
import XuGraph.Chapter03.GridDrawing

namespace Xu.Grid
open Set unitInterval UGraph
variable {V E : Type*} {n : ℕ}
abbrev endPair (A : E → V × V) (e : E) := s((A e).1,(A e).2)

abbrev hitTest (A : E → V × V) (P : V → Point) (M : Fin n → E × E) :=
  (∀ x y, P x = P y → x = y) ∧
  (∀ e, test (fun _ : Fin 1 => A e) P) ∧
  (∀ e f, endPair A e = endPair A f → e = f) ∧
  (∀ e f, e ≠ f →
    same (P (A e).1) (P (A e).2) (P (A f).1) (P (A f).2) ∨
    same (P (A f).1) (P (A f).2) (P (A e).1) (P (A e).2) ∨
    (∃ i, s(e,f) = endPair M i) ∧
      det (P (A e).1) (P (A e).2) (P (A f).1) ≠ det (P (A e).1) (P (A e).2) (P (A f).2))

noncomputable section
variable [Nonempty V] {A : E → V × V} {P : V → Point} {M : Fin n → E × E}

theorem hit_simple (h : hitTest A P M) : (graph A).Simple :=
  ⟨fun e => (simple (h.2.1 e)).1 0,fun e f r => h.2.2.1 e f r⟩

abbrev arc (P : V → Point) (A : E → V × V) (e : E) :=
  Path.segment (point (P (A e).1)) (point (P (A e).2))

def trace (h : hitTest A P M) : (graph A).Trace := by
  let g := Complex.equivRealProdCLM
  exact {
    point := ⟨fun x => g (point (P x)),fun x y eq => h.1 x y (point_inj (g.injective eq))⟩
    first := fun e => (A e).1
    last := fun e => (A e).2
    endpoints := fun _ => rfl
    curve := fun e => (arc P A e).map g.continuous
    avoids := fun e t m x eq => avoids (h.2.1 e) 0 t m x (g.injective eq)
    inj := fun e _ _ _ eq => segment_inj
      (point_inj.ne (fun r => (h.2.1 e).2.1 0 (h.1 _ _ r))) (g.injective eq)
  }

omit [Nonempty V] in
theorem one_hit {a b c d : Point} (h : det a b c ≠ det a b d)
    {t u : I} (x : side a b (Path.segment (point c) (point d) t) = 0)
    (y : side a b (Path.segment (point c) (point d) u) = 0) : t = u := by
  rw [side_line] at x y
  have q : ((t : ℝ)-(u : ℝ))*((det a b c : ℝ)-det a b d) = 0 := by linarith
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right
    (sub_ne_zero.mpr (by exact_mod_cast h))))

theorem hits (h : hitTest A P M) {e f : E} (ne : e ≠ f) {z : Plane}
    (a : (trace h).meets e f z) :
    (∃ i, s(e,f) = endPair M i) ∧ ∀ w, (trace h).meets e f w → z = w := by
  obtain ⟨⟨t,k,r⟩,u,m,v⟩ := a
  have b : arc P A e t = arc P A f u := Complex.equivRealProdCLM.injective (r.trans v.symm)
  have q := side_zero (P (A e).1) (P (A e).2) t
  change side _ _ (arc P A e t) = 0 at q
  rw [b] at q
  rcases h.2.2.2 e f ne with l|l|⟨i,g⟩
  · exact False.elim (side_ne l m q)
  · apply False.elim
    apply side_ne l k
    change side _ _ (arc P A e t) = 0
    rw [b]
    exact side_zero _ _ _
  refine ⟨i,?_⟩
  rintro w ⟨⟨j,_,p⟩,s,_,x⟩
  have c : arc P A e j = arc P A f s := Complex.equivRealProdCLM.injective (p.trans x.symm)
  have d : side (P (A e).1) (P (A e).2) (arc P A f s) = 0 := by rw [← c];exact side_zero _ _ _
  obtain rfl := one_hit g q d
  exact v.symm.trans x

theorem upper [Fintype V] [Fintype E] (h : hitTest A P M) :
    (graph A).crossingNumber ≤ n := by
  classical
  have t (i : Fin n) : ∃ z : Plane, ∀ w,
      (M i).1 ≠ (M i).2 → (trace h).meets (M i).1 (M i).2 w → w = z := by
    by_cases a : (M i).1 ≠ (M i).2 ∧ ∃ z, (trace h).meets (M i).1 (M i).2 z
    · obtain ⟨d,z,k⟩ := a
      exact ⟨z,fun w _ r => ((hits h d k).2 w r).symm⟩
    exact ⟨0,fun w d r => False.elim (a ⟨d,w,r⟩)⟩
  choose z b using t
  apply CrossingsAtMost.le
  refine ⟨trace h, Finset.univ.image (fun i => (endPair M i,z i)),?_,
    Finset.card_image_le.trans (by simp)⟩
  intro e f d w a
  obtain ⟨i,r⟩ := (hits h d a).1
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Prod.ext r.symm ?_⟩
  change z i = w
  rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (b i w d a).symm
  exact (b i w d.symm ⟨a.2,a.1⟩).symm

end
end Xu.Grid
