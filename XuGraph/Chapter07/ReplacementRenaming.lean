import XuGraph.Chapter07.ReplacementLocal
import XuGraph.Chapter01.Isomorphisms

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}
  {u v w : W} {D : DGraph V E} {J : DGraph W F}

namespace Replacement

variable {U : Type*} (P : Ports G W) (Q : Ports G U) {p q : V × W}

def port (p : V × W) := (P.pos.symm p).1

theorem same_edge (h : p ≠ q) : port P p = port P q ↔ next P p = q := by
  obtain ⟨⟨e,b⟩,rfl⟩ := P.pos.surjective p
  obtain ⟨⟨a,c⟩,rfl⟩ := P.pos.surjective q
  rw [reverse,P.pos.injective.eq_iff]
  simp only [port,Equiv.symm_apply_apply]
  rw [P.pos.injective.ne_iff] at h
  cases b <;> cases c <;> simp at * <;> assumption

theorem literal (H : UGraph W F) (h : p ≠ q) :
    (graph P H).Adj p q ↔ (p.1 = q.1 ∧ H.Adj p.2 q.2) ∨
      G.ends (port P p) = s(p.1,q.1) ∧ port P p = port P q := by
  rw [adj,same_edge P h]
  exact or_congr_right ⟨fun r => ⟨r ▸ projected P p,r⟩,And.right⟩

def rename : V × W ≃ V × U := P.pos.symm.trans Q.pos

theorem same_layer (p : V × W) : (rename P Q p).1 = p.1 := by
  obtain ⟨a,rfl⟩ := P.pos.surjective p
  simp only [rename,Equiv.trans_apply,Equiv.symm_apply_apply,P.first,Q.first]

theorem next_rename (p : V × W) : next Q (rename P Q p) = rename P Q (next P p) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := P.pos.surjective p
  simp only [rename,Equiv.trans_apply,Equiv.symm_apply_apply,reverse]

theorem complete_rule (c : H.Complete) (p q : V × W) :
    (graph P H).Adj p q ↔ (p.1 = q.1 ∧ p ≠ q) ∨ next P p = q := by
  rw [adj]
  apply or_congr_left
  apply and_congr_right
  intro e
  constructor
  · rintro ⟨f,t⟩ rfl
    exact c.1.1 f (by rw [UGraph.Loop,t]; rfl)
  exact fun h => c.2 _ _ (fun t => h (Prod.ext e t))

theorem independent {L : Type*} {K : UGraph U L} (s : ∀ e, ¬G.Loop e)
    (c : H.Complete) (d : K.Complete) : (graph P H).Isomorphic (graph Q K) := by
  apply (UGraph.iso_iff (simple P H s c.1).2 (simple Q K s d.1).2).mpr
  refine ⟨rename P Q,fun p q => ?_⟩
  rw [complete_rule P c,complete_rule Q d,same_layer,same_layer,
    (rename P Q).injective.ne_iff,next_rename,(rename P Q).injective.eq_iff]

end Replacement

end
end Xu
