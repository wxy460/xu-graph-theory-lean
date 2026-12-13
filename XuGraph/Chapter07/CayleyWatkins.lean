import XuGraph.Chapter07.CayleyRepresentation
import XuGraph.Chapter07.EdgeOrbits

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph

variable [Fintype E] [DecidableEq V]

theorem regular_action_even {Γ : Type*} [Group Γ] [Fintype Γ]
    (q : Γ ≃ E) (p : Γ →* G.pointGroup) (u v : V)
    (a : ∀ g, G.ends (q g) = s((p g).val u,(p g).val v))
    (t : Γ) (h : (p t).val u = v) : G.EvenGraph := by
  intro w
  let f (z : V) (g : Γ) := if (p g).val z = w then 1 else 0
  have b : ∑ g, f v g = ∑ g, f u g := by
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro g
    change f v g = f u (g*t)
    unfold f
    rw [show (p (g*t)).val u = (p g).val v by rw [map_mul,relGroup_mul,h]]
  refine ⟨∑ g, f u g,?_⟩
  rw [degree,← Equiv.sum_comp q]
  simp only [a,multiplicity,Sym2.lift_mk,Finset.sum_add_distrib]
  exact congrArg ((∑ g, f u g) + ·) b

theorem regular_action_bipartite {Γ : Type*} [Group Γ]
    (q : Γ ≃ E) (p : Γ →* G.pointGroup) (u v : V)
    (a : ∀ g, G.ends (q g) = s((p g).val u,(p g).val v))
    (odd : ¬G.EvenGraph) : G.Bipartite := by
  letI := Fintype.ofEquiv _ q.symm
  let part (w : V) := decide (∃ g, (p g).val u = w)
  have first (g : Γ) : part ((p g).val u) = true :=
    decide_eq_true ⟨g,rfl⟩
  have second (g : Γ) : part ((p g).val v) = false := by
    apply decide_eq_false
    rintro ⟨t,b⟩
    apply odd
    apply regular_action_even q p u v a (g⁻¹*t)
    rw [map_mul,relGroup_mul,b,← relGroup_mul,map_inv,inv_mul_cancel]
    rfl
  refine ⟨part,?_,?_⟩
  · rintro (_|_)
    · exact ⟨_,second 1⟩
    exact ⟨_,first 1⟩
  rintro x y ⟨e,h⟩
  obtain ⟨g,rfl⟩ := q.surjective e
  rw [a,Sym2.eq_iff] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [first,second] <;> decide

theorem watkins [Fintype V] (s : G.Simple) (c : G.Connected) (l : 4 < G.order)
    (d : ¬G.EvenGraph) (b : ¬G.Bipartite) (t : G.EdgeTransitive) :
    PointTransitive G.line.Adj ∧ ¬Cayley.HasModel G.line.Adj := by
  refine ⟨line_transitive s t,?_⟩
  rintro ⟨Γ,gr,⟨r⟩⟩
  obtain ⟨z,hz⟩ := r.steps.nonempty
  have z1 : z ≠ 1 := fun e => r.steps.excludes (e ▸ hz)
  letI : Nontrivial E :=
    ⟨r.label.symm z,r.label.symm 1,fun e => z1 (r.label.symm.injective e)⟩
  let i := lineGroupIso s c l
  let p := i.symm.toMonoidHom.comp r.act
  let e := r.label.symm 1
  obtain ⟨⟨u,v⟩,h⟩ := Sym2.mk_surjective (G.ends e)
  apply b
  refine regular_action_bipartite (r.fromVertex e) p u v (fun g => ?_) d
  have k : edgeAction s (p g) = (r.act g).val :=
    congrArg Subtype.val (i.apply_symm_apply (r.act g))
  rw [Cayley.Model.fromVertex_apply,← k,edgeAction_ends s (p g) e,← h]
  rfl

end UGraph

end
end Xu
