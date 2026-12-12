import XuGraph.Chapter02.OutTreeDegrees
import Mathlib.Data.Fintype.BigOperators

namespace Xu.DGraph
open Finset
variable {V E : Type*} (D : DGraph V E) {x : V}

abbrev Choices (x : V) := (y : {v // v ≠ x}) → {e // D.head e = y.val}

variable [Fintype V] [DecidableEq V] [DecidableEq E]

def chosenArcs (f : D.Choices x) : Finset E := univ.image fun y => (f y).val

theorem chosen_head (f : D.Choices x) {e : E} (m : e ∈ D.chosenArcs f) : D.head e ≠ x := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact (f v).property.symm ▸ v.property

theorem chosen_unique (f : D.Choices x) {e : E} (m : e ∈ D.chosenArcs f)
    (y : {v // v ≠ x}) (h : D.head e = y.val) : e = (f y).val := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  have r : v = y := Subtype.ext ((f v).property.symm.trans h)
  subst v
  rfl

theorem chosen_injective : Function.Injective (D.chosenArcs (x := x)) := by
  intro f g eq
  funext y
  apply Subtype.ext
  apply D.chosen_unique g _ y (f y).property
  rw [← eq]
  exact mem_image.mpr ⟨y,mem_univ _,rfl⟩

omit [Fintype V] [DecidableEq E] in
theorem one_incoming (F : Finset E) (y : V) :
    (D.onEdges F).inDegree y = 1 ↔ ∃! e, e ∈ F ∧ D.head e = y := by
  classical
  rw [inDegree,← sum_filter,sum_const,smul_eq_mul,mul_one,card_eq_one]
  constructor
  · rintro ⟨e,m⟩
    have h : e ∈ univ.filter (fun a => (D.onEdges F).head a = y) := by rw [m];simp
    refine ⟨e,⟨e.property,(mem_filter.mp h).2⟩,?_⟩
    rintro a ⟨ma,b⟩
    have k : (⟨a,ma⟩ : F) ∈ univ.filter (fun i => (D.onEdges F).head i = y) :=
      mem_filter.mpr ⟨mem_univ _,b⟩
    rw [m,mem_singleton] at k
    exact congrArg Subtype.val k
  rintro ⟨e,⟨me,b⟩,l⟩
  refine ⟨⟨e,me⟩,?_⟩
  ext i
  rw [mem_filter,mem_singleton,and_iff_right (mem_univ _)]
  exact ⟨fun z => Subtype.ext (l i ⟨i.property,z⟩),fun z => by subst i;exact b⟩

theorem chosen_tree (h : Chain.Acyclic D.step) (f : D.Choices x) :
    D.SpanningOutTree x (D.chosenArcs f) := by
  rw [SpanningOutTree,out_tree_degrees]
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,r⟩ := D.topological_order h
    exact acyclic_of_order _ q fun u v ⟨e,a⟩ => r u v ⟨e,a⟩
  · apply Nat.eq_zero_of_not_pos
    intro m
    obtain ⟨e,b⟩ := (in_positive_iff _ _).mp m
    exact D.chosen_head f e.property b
  intro v n
  let y : {v // v ≠ x} := ⟨v,n⟩
  rw [D.one_incoming]
  exact ⟨(f y).val,⟨mem_image.mpr ⟨y,mem_univ _,rfl⟩,(f y).property⟩,fun _ m =>
    D.chosen_unique _ m.1 y m.2⟩

theorem choose_tree {F : Finset E} (h : D.SpanningOutTree x F) :
    ∃ f : D.Choices x, D.chosenArcs f = F := by
  obtain ⟨_,z,c⟩ := ((D.onEdges F).out_tree_degrees x).mp h
  have b (y : {v // v ≠ x}) : ∃ e : {e // D.head e = y.val}, e.val ∈ F := by
    obtain ⟨e,⟨m,r⟩,_⟩ := (D.one_incoming F y).mp (c _ y.property)
    exact ⟨⟨e,r⟩,m⟩
  choose f mf using b
  refine ⟨f,?_⟩
  ext e
  constructor
  · rintro m
    obtain ⟨y,_,rfl⟩ := mem_image.mp m
    exact mf y
  intro m
  have n : D.head e ≠ x := fun l => (Nat.ne_of_gt
    (((D.onEdges F).in_positive_iff x).mpr ⟨⟨e,m⟩,l⟩)) z
  let y : {v // v ≠ x} := ⟨D.head e,n⟩
  have u := (D.one_incoming F _).mp (c _ n)
  exact mem_image.mpr ⟨y,mem_univ _,u.unique ⟨mf y,(f y).property⟩ ⟨m,rfl⟩⟩

variable [Fintype E]

noncomputable def outTreeCount (x : V) := by
  classical
  exact #{F : Finset E | D.SpanningOutTree x F}

theorem arborescence_product (h : Chain.Acyclic D.step) (x : V) :
    D.outTreeCount x = ∏ v ∈ univ.erase x, D.inDegree v := by
  classical
  have eq : univ.filter (D.SpanningOutTree x) =
      (univ : Finset (D.Choices x)).image D.chosenArcs := by
    ext F
    simp only [mem_filter,mem_univ,true_and,mem_image]
    exact ⟨D.choose_tree,fun ⟨f,r⟩ => r ▸ D.chosen_tree h f⟩
  rw [outTreeCount,eq,card_image_of_injective _ D.chosen_injective,card_univ,
    prod_subtype (p := fun v => v ≠ x) _ (by simp) D.inDegree]
  unfold Choices
  rw [Fintype.card_pi]
  refine prod_congr rfl fun y _ => ?_
  rw [Fintype.card_subtype,inDegree,← sum_filter,sum_const,smul_eq_mul,mul_one]

end Xu.DGraph
