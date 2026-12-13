import XuGraph.Chapter06.OrbitRatio
import XuGraph.Chapter06.EdgeIsomorphism

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

open Filter
open scoped Topology

theorem first_invariant {o : Bool} (S T : Draw n o) (a : key (Labels n) S = key (Labels n) T) :
    (graph S).ClassOne ↔ (graph T).ClassOne :=
  ((same_class S T).mp a).first_iff (simple_on (full n).1 _) (simple_on (full n).1 _)

noncomputable def ties (n : ℕ) (o : Bool) := sample n o ∩ bad (all n).incidentEdges

theorem bad_iff [Fintype V] (J : V → Finset E) : S ∈ bad J ↔ ∃ x, Tied J x S :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem tied_iff {o : Bool} (S : Draw n o) : S.val ∈ ties n o ↔
    ∃ x y, y ≠ x ∧ (∀ z, (graph S).degree z ≤ (graph S).degree x) ∧
      (graph S).degree y = (graph S).degree x := by
  rw [ties,mem_inter,and_iff_right S.property,bad_iff]
  simp only [Tied,level_eq (full n).1,graph]
  exact ⟨fun ⟨x,d,y,t,g⟩ => ⟨x,y,t,d,g⟩,fun ⟨x,y,t,d,g⟩ => ⟨x,d,y,t,g⟩⟩

theorem ties_bound (p : 0 < L) (m : threshold L ≤ n) (u : 0 < n) (o : Bool) :
    L*(ties n o).card ≤ 6*(sample n o).card := by
  have c (x : Fin (n+1)) : ((all n).incidentEdges x).card = n := by
    rw [(all n).incident_card (full n).1.1,(all n).complete_degree (full n),order]
    simp
  refine le_trans (Nat.mul_le_mul_left L (card_le_card (inter_subset_right ..)))
    ((few (large p m) c (thin (full n).1) (Fintype.card_fin _)).trans ?_)
  have w := enough n u o
  omega

theorem rare_tie (o : Bool) :
    Tendsto (fun n => ((ties n o).card : ℝ)/(sample n o).card) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε e
  obtain ⟨L,l⟩ := exists_nat_gt (6/ε)
  have g := (div_lt_iff₀ e).mp l
  have p : 0 < L := Nat.pos_of_ne_zero fun z => by rw [z] at g; norm_num at g
  refine ⟨threshold L+1,fun n t => ?_⟩
  have u : 0 < n := by omega
  have k : 0 < (sample n o).card := Nat.le_of_mul_le_mul_left
    (show 2*1 ≤ 2*(sample n o).card from (two n u).trans (enough n u o)) (by decide)
  have b : (0 : ℝ) < (sample n o).card := by exact_mod_cast k
  have r : (0 : ℝ) < L := by exact_mod_cast p
  have v : (L : ℝ)*(ties n o).card ≤ 6*((sample n o).card : ℝ) := by
    exact_mod_cast ties_bound p (by omega) u o
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ b]
  apply lt_of_mul_lt_mul_left _ r.le
  rw [← mul_assoc]
  exact v.trans_lt (mul_lt_mul_of_pos_right g b)

end DegreeRace

end Xu.UGraph
