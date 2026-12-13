import XuGraph.Chapter06.ColorEquality
import XuGraph.Chapter01.EulerComplements
import XuGraph.Chapter01.MeanDistance

namespace Xu.ColorCounts
open UGraph Polynomial

theorem star_tree : (starGraph (Fin 3)).Tree := by
  apply (tree_size _).mpr
  exact ⟨completeBipartite_connected _ _,by simp [size,order]⟩

theorem star_count (k : ℕ) : (starGraph (Fin 3)).colorCount k = k * (k-1)^3 := by
  rw [star_tree.colorCount]
  simp [order]

abbrev square := cycleGraph 3

theorem open_square : (square.deletedEdge 3).Tree := by
  let H := square.deletedEdge 3
  have short : ∀ a b, a = b ∨ H.Adj a b ∨ (∃ t, H.Adj a t ∧ H.Adj t b) ∨
      ∃ t u, H.Adj a t ∧ H.Adj t u ∧ H.Adj u b := by
    unfold Adj
    decide +kernel
  refine H.tree_size.mpr ⟨?_,?_⟩
  · intro x y
    rcases short x y with rfl|a|⟨t,b,c⟩|⟨t,u,d,e,f⟩
    · exact .refl
    · exact .single a
    · exact .tail (.single b) c
    exact .tail (.tail (.single d) e) f
  unfold size order
  rw [Fintype.card_subtype_compl (· = (3 : Fin 4)),Fintype.card_subtype_eq,Fintype.card_fin]

theorem square_connected : square.Connected := by
  intro x y
  induction open_square.1 x y with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨a,u⟩ := h
    exact .tail ih ⟨a.val,u⟩

theorem ends : square.ends 3 = s(3,0) := rfl
noncomputable abbrev triangle := square.contractEdge 3 (show 3 ≠ (0 : Fin 4) by decide) ends

theorem triangle_complete : triangle.Complete := by
  let merge (i : Fin 4) : {v : Fin 4 // v ≠ 0} := if h : i = 0 then ⟨3,by decide⟩ else ⟨i,h⟩
  have m : identifyEnds (show 3 ≠ (0 : Fin 4) by decide) = merge := by
    funext i
    by_cases d : i = 0
    · subst i
      simp [merge,identify_self]
    simp [merge,identify_other _ d,d]
  unfold triangle contractEdge
  rw [m]
  unfold Complete Simple Loop Function.Injective Adj
  decide +kernel

theorem triangle_polynomial : triangle.chromaticPolynomial = X * (X-1) * (X-2) := by
  apply triangle.chromatic_eval.unique
  intro k
  have r : triangle.order = 3 := by
    unfold order
    rw [Fintype.card_subtype_compl (· = (0 : Fin 4)),Fintype.card_subtype_eq,Fintype.card_fin]
  rw [triangle_complete.colorCount,r]
  simp only [eval_mul,eval_X,eval_sub,eval_one,eval_ofNat]
  rcases k with _|_|k
  · norm_num [Nat.descFactorial]
  · norm_num [Nat.descFactorial]
  simp [Nat.descFactorial]
  ring

theorem square_polynomial : square.chromaticPolynomial = X * (X-1) * (X^2-3*X+3) := by
  have d := (count_tree_polynomial (square.deleted_simple EulerExamples.square_simple 3)
    open_square.1).mpr open_square
  have t : (square.deletedEdge 3).order - 1 = 3 := by simp [order]
  rw [t] at d
  have e : triangle.CountsColors (X * (X-1) * (X-2)) := triangle_polynomial ▸ triangle.chromatic_eval
  have w := square.chromatic_eval.unique ((square.deletedEdge 3).chromatic_eval.erase_contract e)
  rw [w,d]
  ring

theorem square_count (k : ℕ) :
    (square.colorCount k : ℤ) = (k : ℤ) * (k-1 : ℤ) * ((k : ℤ)^2-3*k+3) := by
  rw [← square.chromatic_eval k,square_polynomial]
  simp

theorem two_colors_exception : square.Simple ∧ square.Connected ∧
    square.colorCount 2 = 2 * (2-1)^(square.order-1) ∧ ¬square.Tree := by
  refine ⟨EulerExamples.square_simple,square_connected,?_,?_⟩
  · have h := square_count 2
    norm_num at h ⊢
    exact_mod_cast h
  rw [square.tree_size]
  simp [size,order]

def doubleEdge : UGraph (Fin 2) (Fin 2) := ⟨inferInstance,fun _ => s(0,1)⟩

theorem single_tree : (pathGraph 1).Tree := by
  refine (tree_size _).mpr ⟨?_,by simp [order,size]⟩
  have p : ∀ x y, x = y ∨ (pathGraph 1).Adj x y := by unfold Adj;decide
  intro x y
  rcases p x y with rfl|h
  · exact .refl
  exact .single h

theorem parallel_exception : doubleEdge.Connected ∧ ¬doubleEdge.Tree ∧
    ∀ k, doubleEdge.colorCount k = k * (k-1)^(doubleEdge.order-1) := by
  have p : ∀ x y, (pathGraph 1).Adj x y ↔ doubleEdge.Adj x y := by unfold Adj;decide
  refine ⟨?_,?_,fun k => (colorCount_congr p k).symm.trans (single_tree.colorCount _)⟩
  · intro x y
    induction single_tree.1 x y with
    | refl => exact .refl
    | tail _ a ih => exact .tail ih ((p _ _).mp a)
  rw [doubleEdge.tree_size]
  simp [size,order]

theorem coefficient_exception :
    (pathGraph 1).chromaticPolynomial = X * (X-1) ∧
    (pathGraph 1).chromaticPolynomial.coeff 1 = -1 ∧ (pathGraph 1).size = 1 := by
  have s := (pathGraph 1).forest_simple single_tree.2
  have t := (count_tree_polynomial s single_tree.1).mpr single_tree
  have h := Simple.second_coefficient s
  simp [order,size] at t h
  exact ⟨t,h,by simp [size]⟩

end Xu.ColorCounts
