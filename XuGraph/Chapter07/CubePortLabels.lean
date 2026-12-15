import XuGraph.Chapter07.TwistReplacement
import XuGraph.Chapter07.CayleyPrism

namespace Xu
open Finset
noncomputable section

namespace CubeRoutes
variable {n : ℕ} {W F : Type*} {H : UGraph W F}

theorem flip_twice (i : Fin n) (v : Word n) : flip i (flip i v) = v := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem separate_flips (v : Word n) : Function.Injective (fun i => flip i v) := by
  intro i j e
  by_contra ne
  have r := congrFun e i
  change flip i v i = flip j v i at r
  simp [flip,ne] at r

def by_index (order : Word n → (W ≃ Fin n)) : Replacement.Labels (graph n) W where
  dest v i := flip (order v i) v
  separate v := (separate_flips v).comp (order v).injective
  onto v w := by
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := change_dim h
      exact ⟨(order v).symm i,by rw [Equiv.apply_symm_apply]⟩
    rintro ⟨i,rfl⟩
    exact toggle _ _

def ports (order : Word n → (W ≃ Fin n)) :=
  (by_index order).ports (UGraph.asGraph_simple _)

def beyond (order : Word n → (W ≃ Fin n)) (p : Word n × W) : Word n × W :=
  let k := order p.1 p.2
  let w := flip k p.1
  (w,(order w).symm k)

theorem beyond_eq (order : Word n → (W ≃ Fin n)) (p : Word n × W) :
    Replacement.next (ports order) p = beyond order p := by
  obtain ⟨v,i⟩ := p
  rw [ports,Replacement.Labels.next_iff]
  exact ⟨rfl,by simp [by_index,beyond,flip_twice]⟩

def linked (order : Word n → (W ≃ Fin n)) (H : UGraph W F) :=
  Replacement.graph (ports order) H

theorem link (order : Word n → (W ≃ Fin n)) (H : UGraph W F) (p q : Word n × W) :
    (linked order H).Adj p q ↔
      (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨ beyond order p = q := by
  rw [linked,Replacement.adj,beyond_eq]

theorem same_order (e : W ≃ Fin n) (H : UGraph W F) (v w : Word n) (i j : W) :
    (linked (fun _ => e) H).Adj (v,i) (w,j) ↔
      (v = w ∧ H.Adj i j) ∨ (i = j ∧ flip (e i) v = w) := by
  simp only [link,beyond,Equiv.symm_apply_apply,Prod.mk.injEq]
  exact or_congr_right (and_comm)

end CubeRoutes

end
end Xu
