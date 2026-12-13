import XuGraph.Chapter06.ChromaticShape

namespace Xu.UGraph
open Polynomial
open scoped Classical
noncomputable section
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E}

def coreMap (l : G.Loopless) :
    E → {p : Sym2 V // p ∈ Set.range G.ends ∧ ¬ p.IsDiag} :=
  fun e => ⟨G.ends e,⟨e,rfl⟩,l e⟩

theorem coreMap_onto (l : G.Loopless) : Function.Surjective (coreMap l) := by
  rintro ⟨p,⟨e,rfl⟩,d⟩
  exact ⟨e,rfl⟩

theorem Loopless.core_size_le [Fintype E]
    [Fintype {p : Sym2 V // p ∈ Set.range G.ends ∧ ¬p.IsDiag}] (l : G.Loopless) :
    G.simpleCore.size ≤ G.size := Fintype.card_le_of_surjective _ (coreMap_onto l)

theorem Simple.core_size [Fintype E]
    [Fintype {p : Sym2 V // p ∈ Set.range G.ends ∧ ¬p.IsDiag}] (s : G.Simple) :
    G.simpleCore.size = G.size :=
  (Fintype.card_congr (Equiv.ofBijective (coreMap (G := G) s.1)
    ⟨fun _ _ h => s.2 (congrArg Subtype.val h),coreMap_onto _⟩)).symm

theorem order_contract [Fintype V] {x y : V} {e : E} (n : x ≠ y) (h : G.ends e = s(x,y)) :
    (G.contractEdge e n h).order = G.order - 1 := by
  unfold order
  rw [Fintype.card_subtype_compl (· = y),Fintype.card_subtype_eq]

theorem erase_size [Fintype E] (G : UGraph V E) (e : E) :
    (G.deletedEdge e).size + 1 = G.size := by
  have m := Fintype.card_pos_iff.mpr (Nonempty.intro e)
  unfold size
  rw [Fintype.card_subtype_compl (· = e),Fintype.card_subtype_eq]
  omega

set_option maxHeartbeats 550000 in
theorem chromatic_induction (m : ℕ) :
    ∀ {V E : Type u} [Fintype V] [Fintype E] (G : UGraph V E), G.Simple →
      G.order + G.size = m → ∃ p, G.CountsColors p ∧ ChromaticShape p G.order G.size := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V E _ _ G s eq
    have pos : 0 < G.order := Fintype.card_pos_iff.mpr G.vertices
    cases isEmpty_or_nonempty E with
    | inl none =>
      have z : G.size = 0 := Fintype.card_eq_zero_iff.mpr none
      refine ⟨X^G.order,?_,z.symm ▸ ChromaticShape.power pos⟩
      intro k
      rw [eval_pow,eval_X,colorCount_edgeless (G := G) none,Nat.cast_pow]
    | inr some =>
      obtain ⟨e⟩ := some
      have a := (G.at_pair e).symm
      have n := distinct_adj s (show G.Adj _ _ from ⟨e,a⟩)
      let H := G.contractEdge e n a
      have l : H.Loopless := s.contract_loopless n a
      have t : H.simpleCore.order = G.order - 1 := order_contract n a
      have d : (G.deletedEdge e).order = G.order := rfl
      have b : H.simpleCore.size ≤ (G.deletedEdge e).size := l.core_size_le
      have f := G.erase_size e
      obtain ⟨p,hp,jp⟩ := ih ((G.deletedEdge e).order + (G.deletedEdge e).size) (by omega)
        _ (G.deleted_simple s e) rfl
      obtain ⟨q,hq,jq⟩ := ih (H.simpleCore.order + H.simpleCore.size) (by omega)
        _ H.simpleCore_simple rfl
      have u : H.CountsColors q := fun k => (hq k).trans (congrArg Nat.cast (l.count_core k))
      refine ⟨p-q,hp.erase_contract u,?_⟩
      rw [t] at jq
      rw [d] at jp
      rw [← f]
      exact jp.sub jq pos

theorem chromatic_exists [Fintype V] (l : G.Loopless) :
    ∃ p, G.CountsColors p ∧ ChromaticShape p G.order G.simpleCore.size := by
  obtain ⟨p,h,d⟩ := chromatic_induction _ G.simpleCore G.simpleCore_simple rfl
  exact ⟨p,fun k => (h k).trans (congrArg Nat.cast (l.count_core k)),d⟩

def chromaticPolynomial (G : UGraph V E) [Fintype V] : ℤ[X] :=
  if l : G.Loopless then (chromatic_exists l).choose else 0

variable [Fintype V]

theorem chromatic_eval (G : UGraph V E) : G.CountsColors G.chromaticPolynomial := by
  unfold chromaticPolynomial
  split
  · rename_i l
    exact (chromatic_exists l).choose_spec.1
  rename_i l
  intro k
  have t : G.colorCount k = 0 := Nat.eq_zero_of_not_pos fun u =>
    l (Colorable.loopless (colorCount_pos.mp u))
  simp [t]

theorem Loopless.chromatic_shape (l : G.Loopless) :
    ChromaticShape G.chromaticPolynomial G.order G.simpleCore.size := by
  rw [chromaticPolynomial,dif_pos l]
  exact (chromatic_exists l).choose_spec.2

theorem Simple.chromatic_shape [Fintype E] (s : G.Simple) :
    ChromaticShape G.chromaticPolynomial G.order G.size := by
  have t := Loopless.chromatic_shape (G := G) s.1
  convert t using 1
  rw [← s.core_size]
  congr 1
  exact Subsingleton.elim _ _

theorem Simple.second_coefficient [Fintype E] (s : G.Simple) :
    G.chromaticPolynomial.coeff (G.order-1) = -(G.size : ℤ) := s.chromatic_shape.next

theorem chromatic_delete_contract {x y : V} {e : E} (n : x ≠ y) (h : G.ends e = s(x,y)) :
    G.chromaticPolynomial =
      (G.deletedEdge e).chromaticPolynomial - (G.contractEdge e n h).chromaticPolynomial :=
  G.chromatic_eval.unique ((G.deletedEdge e).chromatic_eval.erase_contract
    (G.contractEdge e n h).chromatic_eval)

end
end Xu.UGraph
