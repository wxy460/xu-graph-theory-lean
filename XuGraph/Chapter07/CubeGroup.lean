import XuGraph.Chapter07.CubeAction

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace CubeRoutes

theorem changed_aut (p : aut n) (x y : Word n) :
    #(changed (p.val x) (p.val y)) = #(changed x y) := by
  let i : cube n ≃g cube n := ⟨p.val,fun {a b} => by
    have h := p.property a b
    rw [graph,UGraph.asGraph_adj,UGraph.asGraph_adj] at h
    exact h.symm⟩
  have c := iso_edist i x y
  rw [cube_edist,cube_edist,ENat.coe_inj] at c
  exact c

theorem farther (i : Fin n) (x y : Word n) :
    #(changed x y) < #(changed (flip i x) y) ↔ x i = y i := by
  by_cases h : x i = y i
  · have mem : i ∉ changed x y := mt mem_changed.mp (not_not.mpr h)
    have add : changed (flip i x) y = insert i (changed x y) := by
      ext j
      by_cases c : j = i <;> simp [mem_changed,flip,c,h]
    rw [add,card_insert_of_notMem mem]
    exact iff_of_true (by omega) h
  have sub : changed (flip i x) y ⊆ changed x y := by
    intro j hj
    by_cases e : j = i
    · exact e.symm ▸ mem_changed.mpr h
    simpa [mem_changed,flip,e] using hj
  exact iff_of_false (not_lt_of_ge (card_le_card sub)) h

def switchBit (b : Bool) : Equiv.Perm Bool :=
  ⟨fun x => b ^^ x,fun x => b ^^ x,by cases b <;> decide,by cases b <;> decide⟩

theorem switch_eq {b c d : Bool} (h : b = c ↔ false = d) : c = switchBit b d := by
  revert h
  cases b <;> cases c <;> cases d <;> decide

theorem action_onto (n : ℕ) : Function.Surjective (action n) := by
  let o : Word n := fun _ => false
  intro p
  obtain ⟨q,h⟩ := directions p o
  let u : Signed n := ⟨fun i => switchBit (p.val o i),q⟩
  refine ⟨u,Subtype.ext (Equiv.ext fun x => ?_)⟩
  funext j
  obtain ⟨i,rfl⟩ := q.surjective j
  change switchBit (p.val o (q i)) (x (q.symm (q i))) = p.val x (q i)
  rw [q.symm_apply_apply]
  symm
  apply switch_eq
  change _ ↔ o i = x i
  rw [← farther,← farther, ← h,changed_aut,changed_aut]

def signedIso (n : ℕ) : aut n ≃* Signed n :=
  (MulEquiv.ofBijective (action n) ⟨action_inj n,action_onto n⟩).symm

theorem aut_order (n : ℕ) : Nat.card (aut n) = 2 ^ n * n.factorial := by
  rw [Nat.card_congr (signedIso n).toEquiv,SemidirectProduct.card,
    Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_fun,
    Fintype.card_perm,Fintype.card_perm,Fintype.card_bool,Fintype.card_fin]
  rfl

end CubeRoutes

end
end Xu
