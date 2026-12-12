import XuGraph.Chapter02.Cayley
import XuGraph.Chapter01.WalkExamples

namespace Xu
open Matrix Finset
variable {V E : Type*} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

namespace DGraph
variable (D : DGraph V E)

def deleteArc (a : E) : DGraph V {e // e ≠ a} := ⟨D.vertices,fun e => D.ends e⟩

omit [Fintype V] in
theorem laplace_delete_arc (a : E) :
    (D.deleteArc a).underlying.realLaplace =
      D.underlying.realLaplace +
        vecMulVec (fun x => -D.realIncidence x a) (fun x => D.realIncidence x a) := by
  have o : D.underlying.IsOrientation D := rfl
  have p : (D.deleteArc a).underlying.IsOrientation (D.deleteArc a) := rfl
  rw [UGraph.real_gram _ p,UGraph.real_gram _ o]
  ext x y
  rw [Matrix.add_apply,vecMulVec_apply,Matrix.mul_apply,Matrix.mul_apply,
    Fintype.sum_eq_add_sum_subtype_ne _ a,transpose_apply,neg_mul,add_right_comm,add_neg_cancel,zero_add]
  rfl

omit [Fintype E] [DecidableEq E] in
theorem incidence_length (a : E) (n : ¬D.Loop a) :
    ∑ i, -D.realIncidence i a * D.realIncidence i a = -2 := by
  have e := D.incidence_difference (fun x => D.realIncidence x a) a
  simp only [mulVec,dotProduct,transpose_apply] at e
  rw [show (∑ i, -D.realIncidence i a * D.realIncidence i a) =
    -(∑ i, D.realIncidence i a * D.realIncidence i a) by simp [neg_mul],e]
  change D.tail a ≠ D.head a at n
  norm_num [realIncidence,incidence,n,n.symm]

end DGraph

namespace UGraph
variable (G : UGraph V E)

omit [Fintype E] [DecidableEq E] in
theorem complete_delete_connected (h : G.Complete) (n : 3 ≤ G.order) (e : E) :
    (G.deletedEdge e).Connected := by
  intro x y
  by_cases t : x = y
  · subst y;exact .refl
  obtain ⟨a,ha⟩ := h.2 x y t
  by_cases ne : a = e
  · subst a
    have lt : #({x,y} : Finset V) < #(@univ V _) := by
      rw [card_univ]
      have b := card_insert_le x {y}
      rw [card_singleton] at b
      change 3 ≤ Fintype.card V at n
      omega
    obtain ⟨z,_,out⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert,mem_singleton,not_or] at out
    obtain ⟨b,hb⟩ := h.2 x z (Ne.symm out.1)
    obtain ⟨d,hd⟩ := h.2 z y out.2
    have no : z ∉ G.ends e := by rw [ha,Sym2.mem_iff];tauto
    have nb : b ≠ e := by rintro rfl;apply no;rw [hb];simp
    have nd : d ≠ e := by rintro rfl;apply no;rw [hd];simp
    exact .tail (.single ⟨⟨b,nb⟩,hb⟩) ⟨⟨d,nd⟩,hd⟩
  exact .single ⟨⟨a,ne⟩,ha⟩

theorem missing_edge_shift (h : G.Complete) (e : E) :
    (G.deletedEdge e).shiftedLaplace.det =
      (G.order : ℝ)^G.order - 2*(G.order : ℝ)^(G.order-1) := by
  let D := G.orient fun _ => false
  have o : D.underlying = G := G.orient_valid _
  have n : ¬D.Loop e := by
    intro b
    apply h.1.1 e
    rw [Loop,← o]
    change (s(D.tail e,D.head e)).IsDiag
    rw [show D.tail e = D.head e from b]
    rfl
  have a := D.laplace_delete_arc e
  change (D.underlying.deletedEdge e).realLaplace = _ at a
  rw [o] at a
  rw [shiftedLaplace,a,add_right_comm,show G.realLaplace + allOnes V ℝ = G.shiftedLaplace from rfl,
    G.complete_shift h,scalar_rank_one,D.incidence_length e n]
  unfold order
  ring

theorem missing_edge_trees (h : G.Complete) (n : 3 ≤ G.order) (e : E) :
    (G.deletedEdge e).treeCount = (G.order-2)*G.order^(G.order-3) := by
  have r : (G.order : ℝ)^G.order - 2*(G.order : ℝ)^(G.order-1) =
      (G.order : ℝ)^2 * (G.deletedEdge e).treeCount :=
    (G.missing_edge_shift h e).symm.trans
      ((G.deletedEdge e).det_ones_laplace (G.complete_delete_connected h n e))
  have p : 0 < G.order := by omega
  have eq : ((G.deletedEdge e).treeCount : ℝ) =
      ((G.order : ℝ)-2)*(G.order : ℝ)^(G.order-3) := by
    apply mul_left_cancel₀ (show (G.order : ℝ)^2 ≠ 0 by positivity)
    have l : (G.order : ℝ)^G.order = (G.order : ℝ)^(G.order-3)*(G.order : ℝ)^3 := by
      rw [← pow_add,Nat.sub_add_cancel n]
    have m : (G.order : ℝ)^(G.order-1) = (G.order : ℝ)^(G.order-3)*(G.order : ℝ)^2 := by
      rw [← pow_add,show G.order-3+2 = G.order-1 by omega]
    rw [← r,l,m]
    ring
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_sub (by omega : 2 ≤ G.order)] at eq
  exact_mod_cast eq

theorem missing_edge_exception : (cycleGraph 2).Complete ∧
    ∀ e, ((cycleGraph 2).deletedEdge e).treeCount = 1 ∧
      ((cycleGraph 2).deletedEdge e).treeCount ≠ (3-2)*3^3-3 := by
  have h : (cycleGraph 2).Complete := by
    constructor
    · constructor
      · intro e
        unfold Loop
        decide +revert
      intro x y
      decide +revert
    change ∀ x y : Fin 3, x ≠ y → ∃ e, (cycleGraph 2).ends e = s(x,y)
    decide
  refine ⟨h,fun e => ?_⟩
  rw [missing_edge_trees _ h (by decide)]
  decide

end UGraph
end Xu
