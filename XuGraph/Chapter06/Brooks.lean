import XuGraph.Chapter06.BrooksGreedy
import XuGraph.Chapter06.CriticalCycles
import XuGraph.Chapter06.CriticalComplete
import XuGraph.Chapter02.ForestComponents
import XuGraph.Chapter01.GirthBounds

namespace Xu.UGraph
open Finset
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {k : ℕ}

theorem color_components : G.Colorable k ↔
    ∀ v, (G.restrict (G.component v)).Colorable k := by
  refine ⟨fun c v => c.restrict _,fun t => ?_⟩
  have q (v) : G.Paintable k {y | G.related.r v y} :=
    (paintable_iff ⟨v,G.related.refl v⟩).mpr (t v)
  choose f p using q
  let w (x : V) := (Quotient.mk G.related x).out
  have r (x) : G.related.r (w x) x := Quotient.exact (Quotient.out_eq _)
  refine ⟨fun x => f (w x) x,?_⟩
  intro x y e
  have eq : w x = w y := congrArg Quotient.out
    (Quotient.sound (s := G.related) (show Relation.ReflTransGen G.Adj x y from .single e))
  change f (w x) x ≠ f (w y) y
  rw [← eq]
  exact p _ _ (r x) y ((show Relation.ReflTransGen G.Adj (w x) x from r x).tail e) e

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem Critical.size_iff (h : G.Critical k) :
    G.order*(k-1)+1 ≤ 2*G.size ↔ k ≤ G.maxDegree := by
  constructor
  · intro t
    have b := G.average_bounds.2
    by_contra! r
    have := Nat.mul_le_mul_left G.order (Nat.le_sub_one_of_lt r)
    omega
  intro d
  have a : ∃ x, k ≤ G.degree x := by
    by_contra! n
    haveI := G.vertices
    have p : G.maxDegree ≤ k-1 := sup'_le univ_nonempty G.degree
      fun v _ => Nat.le_sub_one_of_lt (n v)
    have := h.two
    omega
  obtain ⟨x,q⟩ := a
  have t := h.two
  have c := sum_lt_sum (s := univ) (f := fun _ => k-1) (g := G.degree) (fun i _ => h.lower i)
    ⟨x,mem_univ _,by change k-1 < G.degree x;omega⟩
  rw [sum_const,smul_eq_mul,card_univ,G.handshaking] at c
  exact c

theorem Critical.size_lower (h : G.Critical k) (t : 4 ≤ k) (n : ¬G.Complete) :
    G.order*(k-1)+1 ≤ 2*G.size := h.size_iff.mpr (h.brooks t n)

theorem brooks_of_size (s : G.Simple) (g : G.Connected)
    (n : ¬G.Complete) (o : ¬(G.CycleGraph ∧ Odd G.order))
    (bound : ∀ r, 4 ≤ r → G.Critical r → G.order*(r-1)+1 ≤ 2*G.size) :
    G.Colorable G.maxDegree := by
  have l : G.Loopless := s.1
  by_contra p
  have d := lt_of_not_ge (mt l.chi_le.mp p)
  have t := l.chi_spec
  have a : 2 ≤ G.chi := by
    by_contra! f
    have b : G.chi = 1 := by have := t.pos;omega
    rw [b] at t
    have j := chi_one.mp t
    apply n
    refine ⟨s,fun x y u => ?_⟩
    obtain ⟨e,_⟩ := G.connected_iff_cut.mp g {x} ⟨x,rfl⟩ ⟨y,Ne.symm u⟩
    exact (j.false e).elim
  have h := t.extremal g a d
  rcases (show G.chi = 2 ∨ G.chi = 3 ∨ 4 ≤ G.chi by omega) with e|e|e
  · rw [e] at h
    exact n h.two_vertices.1
  · rw [e] at h
    exact o ((critical_three s).mp h)
  exact d.not_ge (h.size_iff.mp (bound _ e h))

theorem brooks (s : G.Simple) (g : G.Connected)
    (n : ¬G.Complete) (o : ¬(G.CycleGraph ∧ Odd G.order)) : G.Colorable G.maxDegree :=
  brooks_of_size s g n o fun _ t h => h.size_lower t n

theorem brooks_iff_size :
    (G.Simple → G.Connected → ¬G.Complete → ¬(G.CycleGraph ∧ Odd G.order) →
      G.Colorable G.maxDegree) ↔
    (∀ r, 4 ≤ r → G.Critical r → ¬G.Complete → G.order*(r-1)+1 ≤ 2*G.size) := by
  refine ⟨fun p r a h n => ?_,fun p s g n o => brooks_of_size s g n o fun r a h => p r a h n⟩
  have no : ¬(G.CycleGraph ∧ Odd G.order) := by
    rintro ⟨c,j⟩
    have := h.value.2 (c.three h.simple j).1
    omega
  exact h.size_iff.mpr (h.value.2 (p h.simple h.robust.block.1 n no))

theorem complete_max (h : G.Complete) : G.maxDegree = G.order-1 :=
  G.regular_max (G.complete_degree h)

theorem brooks_equality (s : G.Simple) (g : G.Connected) :
    G.HasChromaticNumber (G.maxDegree+1) ↔ G.Complete ∨ G.CycleGraph ∧ Odd G.order := by
  have n : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
  refine ⟨fun h => or_iff_not_imp_left.mpr fun p => ?_,?_⟩
  · by_contra o
    exact (has_chi_succ.mp h).2 (brooks s g p o)
  rintro (t|⟨h,o⟩)
  · rw [complete_max t,Nat.sub_add_cancel n]
    exact (chi_order s).mpr t
  rw [G.regular_max h.2]
  exact h.three s o

theorem Loopless.component_degree (l : G.Loopless) (H : Subgraph G.Inc) :
    (G.restrict H).maxDegree ≤ G.maxDegree := by
  haveI := H.nonempty.to_subtype
  exact sup'_le univ_nonempty _ fun x _ =>
    (l.degree_restrict H x).trans (le_sup' G.degree (mem_univ _))

theorem general_brooks (s : G.Simple) (d : G.maxDegree ≤ k) (t : 2 ≤ k)
    (n : ∀ x, (G.restrict (G.component x)).Complete → (G.restrict (G.component x)).order ≠ k+1)
    (o : k = 2 → ∀ x, ¬ ((G.restrict (G.component x)).CycleGraph ∧
      Odd (G.restrict (G.component x)).order)) : G.Colorable k := by
  have l : G.Loopless := s.1
  apply color_components.mpr
  intro x
  let H := G.restrict (G.component x)
  have u : H.maxDegree ≤ k := (l.component_degree _).trans d
  have a : H.Simple := restrict_simple s _
  by_cases e : H.Complete
  · have := n x e
    change H.order ≠ _ at this
    rw [complete_max e] at u
    exact (Loopless.order_colorable (G := H) a.1).mono (by omega)
  by_cases b : k = 2
  · exact (brooks a (G.component_connected x) e (o b x)).mono u
  by_cases m : H.CycleGraph ∧ Odd H.order
  · exact Colorable.mono (m.1.three a m.2).1 (by omega)
  exact (brooks a (G.component_connected x) e m).mono u

theorem generalized_two (s : G.Simple) (b : G.maxDegree = 2)
    (o : ∀ x, ¬ ((G.restrict (G.component x)).CycleGraph ∧
      Odd (G.restrict (G.component x)).order)) : G.Colorable G.maxDegree := by
  rw [b]
  apply general_brooks s b.le le_rfl _ (fun _ => o)
  intro x c e
  have h := c.critical (by omega)
  rw [e] at h
  exact o x ((critical_three c.1).mp h)

end Xu.UGraph
