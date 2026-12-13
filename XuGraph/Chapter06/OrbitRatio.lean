import XuGraph.Chapter06.GraphOrbits
import XuGraph.Chapter06.FirstLimit

namespace Xu.UGraph
namespace DegreeRace
open Finset Equiv
open scoped Classical
variable {V E : Type*} [Fintype E] [DecidableEq E] {p : Perm E}
  {A S T : Finset E} {U W : Finset (Finset E)} {m n L q : ℕ}

noncomputable def choices (n : ℕ) (o : Bool) := univ.filter fun S : Draw n o => (graph S).ClassOne

theorem choices_count (n : ℕ) (o : Bool) : (choices n o).card = (good n o).card := by
  refine card_bij (fun S _ => S.val)
    (fun S m => mem_filter.mpr ⟨S.property,(mem_filter.mp m).2⟩)
    (fun _ _ _ _ e => Subtype.ext e) ?_
  intro S m
  obtain ⟨i,u⟩ := mem_filter.mp m
  exact ⟨⟨S,i⟩,mem_filter.mpr ⟨mem_univ _,u⟩,rfl⟩

noncomputable def classes (n : ℕ) (o : Bool) := countOrbits (Labels n) (Draw n o)

noncomputable def firstClasses (n : ℕ) (o : Bool) :=
  (images (Labels n) (choices n o)).card

theorem factorial_bound (n : ℕ) (o : Bool) :
    (sample n o).card ≤ classes n o * Fintype.card (Labels n) ∧
    classes n o * Fintype.card (Labels n) ≤ (sample n o).card + extra (@rename n) := by
  have a := lower_orbits (Labels n) (Draw n o)
  have b := upper_orbits (Labels n) (X := Draw n o)
    (fun π => (fixed (rename π)).card) fun π _ => fixed_le o π
  rw [Fintype.card_coe] at a b
  exact ⟨a,b⟩

theorem orbits_bound {a b A B g t : ℕ} (p : 0 < g)
    (u : a ≤ A*g) (v : b ≤ B*g) (w : B*g ≤ b+t)
    (s : L*(b-a) ≤ 6*b) (r : L*t ≤ 2*b) : L*(B-A) ≤ 8*B := by
  have e : (B-A)*g ≤ b-a+t := by rw [Nat.sub_mul]; omega
  apply Nat.le_of_mul_le_mul_right _ p
  rw [mul_assoc, mul_assoc 8]
  refine le_trans (Nat.mul_le_mul_left _ e) ?_
  rw [mul_add]
  omega

theorem by_class (o : Bool) (p : 0 < L) (m : threshold L ≤ n) (d : 6*(512*L+16)+1 ≤ n) :
    L*(classes n o - firstClasses n o) ≤ 8*classes n o := by
  have u : 0 < n := by omega
  have v := lower_images (Labels n) (choices n o)
  rw [choices_count] at v
  obtain ⟨a,b⟩ := factorial_bound n o
  exact orbits_bound Fintype.card_pos v a b (bounded p m u o)
    ((few_fixed d).trans (enough n u o))

open Filter
open scoped Topology

noncomputable def fraction (n : ℕ) (o : Bool) : ℝ :=
  (firstClasses n o : ℝ)/classes n o

theorem unlabelled (o : Bool) :
    Tendsto (fun n => fraction n o) atTop (𝓝 1) := by
  refine tends (fun n => firstClasses n o) (fun n => classes n o) 8 ?_
  intro L p
  refine ⟨threshold L+6*(512*L+16)+1,fun n h =>
    ⟨upper_images (Labels n) (choices n o),?_,by_class o p (by omega) (by omega)⟩⟩
  apply Nat.pos_of_ne_zero
  intro e
  have b := (factorial_bound n o).1
  change classes n o = 0 at e
  rw [e,zero_mul] at b
  have u : 0 < n := by omega
  have t := (two n u).trans (enough n u o)
  omega

end DegreeRace

end Xu.UGraph
