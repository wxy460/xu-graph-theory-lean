import XuGraph.Chapter01.GraphLaplacian
import XuGraph.Chapter01.Connectivity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered

namespace Xu
open Matrix
variable {V E : Type*} [DecidableEq V] [Fintype V]

namespace DGraph
variable (D : DGraph V E)

noncomputable def realIncidence := D.incidence.map (Int.castRingHom ℝ)

theorem incidence_difference (f : V → ℝ) (e : E) :
    (D.realIncidenceᵀ *ᵥ f) e = f (D.tail e) - f (D.head e) := by
  simp [realIncidence,mulVec,dotProduct,incidence,sub_mul,ite_mul,Finset.sum_sub_distrib]

theorem incidence_kernel (f : V → ℝ) :
    f ∈ LinearMap.ker D.realIncidenceᵀ.mulVecLin ↔
      ∀ x y, D.related.r x y → f x = f y := by
  rw [LinearMap.mem_ker,mulVecLin_apply]
  constructor
  · intro k
    have edge (x y) (a : D.Arc x y) : f x = f y := by
      obtain ⟨e,m⟩ := a
      have h := congrFun k e
      rw [incidence_difference,Pi.zero_apply,sub_eq_zero] at h
      simpa [tail,head,m] using h
    intro x y p
    change Relation.ReflTransGen D.Adj x y at p
    induction p with
    | refl => rfl
    | @tail a b _ t ih => exact ih.trans (t.elim (edge a b) (fun s => (edge b a s).symm))
  intro h
  funext e
  rw [incidence_difference,Pi.zero_apply,sub_eq_zero]
  exact h _ _ (Relation.ReflTransGen.single (r := D.Adj) (.inl ⟨e,rfl⟩))

noncomputable def kernelEquiv :
    (Quotient D.related → ℝ) ≃ₗ[ℝ] LinearMap.ker D.realIncidenceᵀ.mulVecLin where
  toFun f := ⟨fun x => f (Quotient.mk D.related x),
    (D.incidence_kernel _).mpr (fun _ _ e => congrArg f (Quotient.sound e))⟩
  invFun g := Quotient.lift g.val (fun _ _ e => (D.incidence_kernel _).mp g.property _ _ e)
  left_inv := by
    intro f
    funext q
    exact Quotient.inductionOn q fun _ => rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem incidence_rank [Fintype E] :
    D.realIncidence.rank + D.components = D.order := by
  classical
  letI := Fintype.ofFinite (Quotient D.related)
  have k := D.kernelEquiv.finrank_eq
  rw [Module.finrank_pi] at k
  rw [← rank_transpose,rank,components,Nat.card_eq_fintype_card,k,
    LinearMap.finrank_range_add_finrank_ker,Module.finrank_pi,order]

end DGraph

namespace UGraph
variable [Fintype E] (G : UGraph V E)

noncomputable def realLaplace := G.laplace.map (Int.castRingHom ℝ)

omit [Fintype V] in
theorem real_gram {D : DGraph V E} (h : G.IsOrientation D) :
    G.realLaplace = D.realIncidence * D.realIncidenceᵀ := by
  rw [realLaplace,← h.laplace_eq,Matrix.map_mul]
  rfl

theorem laplace_psd : G.realLaplace.PosSemidef := by
  rw [G.real_gram (G.orient_valid (fun _ => false)),
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem laplace_rank : G.Connected ↔ G.realLaplace.rank = G.order - 1 := by
  let D := G.orient (fun _ => false)
  have h : G.IsOrientation D := G.orient_valid _
  have conn : D.Connected ↔ G.Connected := D.connected_underlying.trans (by
    rw [show D.underlying = G from h])
  rw [← conn,D.connected_iff_one,G.real_gram h,Matrix.rank_self_mul_transpose]
  have eq := D.incidence_rank
  haveI := G.vertices
  have pos := Fintype.card_pos (α := V)
  unfold DGraph.order at eq
  unfold order
  omega

end UGraph
end Xu
