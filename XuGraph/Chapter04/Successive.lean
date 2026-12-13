import XuGraph.Chapter04.Klein
import XuGraph.Chapter04.PricePerturbation

namespace Xu.CostNetwork
open Finset Relation
variable {V E : Type*} [Fintype E] [DecidableEq V] (C : CostNetwork V E)
  {f g : E → ℝ} {p : C.net.Route}

theorem zero_cheapest (h : ∀ i, 0 ≤ C.price i) : C.Cheapest 0 := by
  refine ⟨C.net.zero_flow,fun g a _ => ?_⟩
  simp only [cost,Pi.zero_apply,zero_mul,sum_const_zero]
  exact sum_nonneg (fun i _ => mul_nonneg (a.1 i).1 (h i))

def Successive (g f : E → ℝ) := C.Cheapest f ∧
  ∃ p, C.FirstBest f p ∧ g = C.net.augment f p

def ByPrice (δ r : ℝ) (g f : E → ℝ) := C.Cheapest f ∧
  ∃ p, C.ShiftBest δ f p ∧ p.pathWeight (C.shifted δ) = r ∧ g = C.net.augment f p

omit [Fintype E] [DecidableEq V] in
theorem first_least (b : C.FirstBest f p) : C.LeastRoute f p :=
  C.least_of_shortest b.2.1 (C.net.graph.signed_simple p b.1)

theorem first_filter {δ : ℝ} (d : C.PreservesOrder δ) (t : C.Successive g f) :
    ∃ r, C.ByPrice δ r g f := by
  obtain ⟨h,q,a,rfl⟩ := t
  exact ⟨_,h,q,C.best_shift d a,rfl,rfl⟩

variable [DecidableEq E] [Fintype V]

theorem price_terminates {δ : ℝ} (d : 0 < δ) :
    WellFounded (fun g f => ∃ r, C.ByPrice δ r g f) := by
  apply finite_phases (C.ByPrice δ)
  · apply (Set.finite_range (fun s : Finset (E × Bool) => ∑ i ∈ s, C.shifted δ i)).subset
    rintro _ ⟨_,_,_,p,u,rfl,_⟩
    exact ⟨p.edges.toFinset,List.sum_toFinset _ (p.simple_path C.net.graph.paired.compatible u.1).1⟩
  rintro _ _ f ⟨h,p,u,rfl,rfl⟩
  obtain ⟨π,m,t⟩ := C.net.graph.paired.tight_potential _ _ (C.shift_conservative d.le h)
    p u.2.1 (fun q b a => u.2.2 q a b)
  refine ⟨C.Feasible δ π,fun v => (C.tightEdges δ π v).card,m,?_⟩
  rintro v i _ _ ⟨_,q,b,rfl,rfl⟩
  constructor
  · rw [← t]
    exact sub_le_iff_le_add'.mpr (C.net.graph.paired.potential_lower _ _ i q b.2.1)
  intro eq
  have l : π C.net.sink = π C.net.source + q.pathWeight (C.shifted δ) := by linarith
  rw [← C.revise_full]
  exact C.fewer_tight d i ⟨C.net.graph.signed_simple q b.1,b.2.1⟩ l
    (C.net.bottleneck_pos (f := v) (p := q) ⟨b.1,b.2.1⟩).le (C.net.bottleneck_attained v q)

theorem successive_terminates : WellFounded C.Successive := by
  obtain ⟨δ,d⟩ := C.small_shift
  exact (C.price_terminates d.1).mono fun _ _ => C.first_filter d

theorem successive_gain (a : C.Successive g f) :
    C.Cheapest g ∧ C.net.value f < C.net.value g := by
  obtain ⟨h,p,b,rfl⟩ := a
  exact ⟨C.augment_least h (C.first_least b),(C.net.revised h.1 (C.first_least b).1).2.2⟩

theorem successive_stop (a : C.Cheapest f) :
    (¬ ∃ g, C.Successive g f) ↔ C.Optimal f := by
  refine ⟨fun h => ⟨(C.net.maximum_iff a.1).mpr (fun u => ?_),a⟩,?_⟩
  · obtain ⟨p,t⟩ := C.choose_first a u
    exact h ⟨_,a,p,t,rfl⟩
  rintro ⟨m,_⟩ ⟨g,t⟩
  obtain ⟨b,l⟩ := C.successive_gain t
  exact l.not_ge (m.2 _ b.1)

theorem successive_correct (a : C.Cheapest f) :
    ∃ g, ReflTransGen C.Successive g f ∧ C.Optimal g := by
  obtain ⟨g,w,t⟩ := finite_finish C.successive_terminates f
  refine ⟨g,w,(C.successive_stop ?_).mp t⟩
  clear t
  induction w with
  | refl => exact a
  | tail _ l ih => exact ih (C.successive_gain l).1

theorem from_zero (h : ∀ i, 0 ≤ C.price i) :
    ∃ g, ReflTransGen C.Successive g 0 ∧ C.Optimal g :=
  C.successive_correct (C.zero_cheapest h)

theorem from_arbitrary (a : C.net.Flow f) :
    ∃ h g, ReflTransGen C.Klein h f ∧ C.net.value h = C.net.value f ∧
      C.Cheapest h ∧ ReflTransGen C.Successive g h ∧ C.Optimal g := by
  obtain ⟨h,w,t⟩ := finite_finish C.klein_terminates f
  have z : C.net.Flow h ∧ C.net.value h = C.net.value f := by
    clear t
    induction w with
    | refl => exact ⟨a,rfl⟩
    | tail _ l ih =>
      obtain ⟨b,k⟩ := C.same_value a (C.klein_cancel l)
      exact ⟨(ih b).1,(ih b).2.trans k⟩
  have b : C.Cheapest h := by
    rw [C.cheapest_iff_no_negative z.1,← C.profitable_iff,← C.klein_iff]
    exact t
  obtain ⟨g,u,v⟩ := C.successive_correct b
  exact ⟨h,g,w,z.2,b,u,v⟩

end Xu.CostNetwork
