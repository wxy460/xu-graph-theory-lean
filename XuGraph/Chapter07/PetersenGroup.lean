import XuGraph.Chapter07.EdgeAction
import XuGraph.Chapter07.Relabeling
import XuGraph.Chapter01.PetersenLine

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
open Whitney

theorem preserves_joints [Fintype V] (s : G.Simple) (c : G.Connected) (l : 4 < G.order)
    (i : G.line ≃g G.line) : Preserves i := by
  by_contra r
  obtain ⟨p⟩ := frame_of_failure s i r
  have a : (univ : Finset V) ⊆ {p.x,p.y,p.z,p.w} := by
    intro u _
    simpa only [mem_insert,mem_singleton] using
      (show u = p.x ∨ u = p.y ∨ u = p.z ∨ u = p.w from p.all_inside c s u)
  have b := card_le_card a
  rw [card_univ] at b
  have e₁ := card_insert_le p.x {p.y,p.z,p.w}
  have e₂ := card_insert_le p.y {p.z,p.w}
  have e₃ := card_insert_le p.z {p.w}
  rw [card_singleton] at e₃
  unfold order at l
  omega

theorem line_lift [Fintype V] [Nontrivial E] (s : G.Simple) (c : G.Connected) (l : 4 < G.order)
    (q : Equiv.Perm E) (e : G.EdgeIso G q) : ∃ p : G.pointGroup, edgeAction s p = q := by
  let i : G.line ≃g G.line := ⟨q,fun {a b} => (e a b).symm⟩
  choose f hf using star_exact s s c i (preserves_joints s c l i) (preserves_joints s c l i.symm)
  have injective : Function.Injective f := by
    intro x y h
    apply star_injective s c
    intro a
    rw [hf x a,hf y a,h]
  let p := Equiv.ofBijective f ⟨injective,Finite.surjective_of_injective injective⟩
  have u : G.Induced G p q := by
    intro a
    apply Sym2.ext
    intro y
    obtain ⟨x,rfl⟩ := p.surjective y
    rw [Sym2.mem_map]
    simp only [p.injective.eq_iff,exists_eq_right]
    exact (hf x a).symm
  exact ⟨⟨p,u.point⟩,(edgeAction_ends s _).unique s u⟩

theorem line_group [Fintype V] [Nontrivial E] (s : G.Simple) (c : G.Connected) (l : 4 < G.order) :
    edgeGroup s = relGroup G.line.Adj := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    exact edgeAction_edge s p
  exact line_lift s c l q

def lineGroupIso [Fintype V] [Nontrivial E] (s : G.Simple) (c : G.Connected) (l : 4 < G.order) :
    G.pointGroup ≃* relGroup G.line.Adj :=
  let inj := (edgeAction_iff_rows s).mpr
    (show Function.Injective G.rows from fun _ _ h => star_injective s c (Set.ext_iff.mp h))
  (MulEquiv.ofBijective (edgeAction s).rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h),(edgeAction s).rangeRestrict_surjective⟩).trans
      (MulEquiv.subgroupCongr (line_group s c l))

def completeGroupIso (t : G.Complete) : G.pointGroup ≃* Equiv.Perm V :=
  (MulEquiv.subgroupCongr ((full_group_iff G.Adj (G.toSimpleGraph t.1).loopless.irrefl).mpr
    (.inl t.2))).trans Subgroup.topEquiv

end UGraph

namespace Petersen

theorem pairs_connected : pairs.Connected := by
  intro x y
  by_cases e : x = y
  · subst y; exact .refl
  exact .single (pairs_complete.2 x y e)

theorem group_pairs : petersen.pointGroup = relGroup pairs.line.Adj := by
  rw [← complement_line]
  exact (simpleRelation (petersen.toSimpleGraph simple)).complement_group

def pointIso : petersen.pointGroup ≃* Equiv.Perm (Fin 5) :=
  (MulEquiv.subgroupCongr group_pairs).trans
    ((UGraph.lineGroupIso pairs_complete.1 pairs_connected (by decide)).symm.trans
      (UGraph.completeGroupIso pairs_complete))

theorem aut_order : Nat.card petersen.pointGroup = 120 := by
  rw [Nat.card_congr pointIso.toEquiv,Nat.card_eq_fintype_card,Fintype.card_perm]
  rfl

end Petersen

end
end Xu
