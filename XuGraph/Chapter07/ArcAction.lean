import XuGraph.Chapter07.PointGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace DGraph
variable {D : DGraph V E}

def edgeAction (s : D.Simple) : D.pointGroup →* Equiv.Perm E where
  toFun p := derived s s (p := p.val) p.property
  map_one' := (derived_ends s s (p := 1) (fun _ _ => Iff.rfl)).unique s (fun _ => rfl)
  map_mul' p q := by
    have i := derived_ends s s (p := p.val) p.property
    have j := derived_ends s s (p := q.val) q.property
    apply (derived_ends s s (p := (p*q).val) (p*q).property).unique s
    intro a
    exact (i _).trans (by rw [tail,head,j]; rfl)

def edgeGroup (s : D.Simple) := (edgeAction s).range

theorem edgeAction_ends (s : D.Simple) (p : D.pointGroup) :
    D.Induced D p.val (edgeAction s p) := derived_ends s s p.property

theorem edgeAction_edge (s : D.Simple) (p : D.pointGroup) :
    D.EdgeIso D (edgeAction s p) := (edgeAction_ends s p).edge

def Bare (D : DGraph V E) (x : V) := ∀ i, D.endpoint i ≠ x

theorem bare_iff : D.Bare x ↔ ∀ e, ¬D.Inc e x := by
  unfold Bare Inc
  simp [Prod.forall,endpoint,Bool.forall_bool,and_comm,forall_and]

theorem bare_map (s : D.Simple) (p : D.pointGroup) (x : V) :
    D.Bare (p.val x) ↔ D.Bare x := by
  rw [bare_iff,bare_iff,(edgeAction s p).surjective.forall]
  simp [Inc,tail,head,edgeAction_ends s p _]

theorem edgeAction_eq (s : D.Simple) (p q : D.pointGroup) :
    edgeAction s p = edgeAction s q ↔ ∀ i, p.val (D.endpoint i) = q.val (D.endpoint i) := by
  constructor
  · intro h i
    rcases i with ⟨a,b⟩
    have r := edgeAction_ends s p a
    rw [h,edgeAction_ends s q a] at r
    cases b
    · exact (Prod.mk.inj r).1.symm
    · exact (Prod.mk.inj r).2.symm
  intro h
  ext e
  apply s.2
  rw [edgeAction_ends s p e,edgeAction_ends s q e]
  exact Prod.ext (h (e,false)) (h (e,true))

theorem exchange_bare (s : D.Simple) (i : D.Bare x) (j : D.Bare y) (n : x ≠ y) :
    ∃ p : D.pointGroup, p ≠ 1 ∧ edgeAction s p = 1 := by
  have h (a : E × Bool) : Equiv.swap x y (D.endpoint a) = D.endpoint a :=
    Equiv.swap_apply_of_ne_of_ne (i _) (j _)
  have u : D.Induced D (Equiv.swap x y) 1 := fun e =>
    Prod.ext (h (e,false)).symm (h (e,true)).symm
  let p : D.pointGroup := ⟨_,u.point⟩
  refine ⟨p,fun r => ?_,(edgeAction_ends s p).unique s u⟩
  have t : Equiv.swap x y x = x := congrArg (fun q : D.pointGroup => q.val x) r
  exact n (t.symm.trans (Equiv.swap_apply_left _ _))

theorem edgeAction_injective (s : D.Simple) :
    Function.Injective (edgeAction s) ↔ Set.Subsingleton {x | D.Bare x} := by
  constructor
  · intro h x i y j
    by_contra n
    obtain ⟨p,r,t⟩ := exchange_bare s i j n
    exact r (h (t.trans (map_one _).symm))
  intro a p q h
  ext x
  by_cases b : D.Bare x
  · exact a ((bare_map s p x).mpr b) ((bare_map s q x).mpr b)
  unfold Bare at b
  push Not at b
  obtain ⟨i,rfl⟩ := b
  exact (edgeAction_eq s p q).mp h i

theorem point_edge_groups [Finite V] (s : D.Simple) :
    Nonempty (D.pointGroup ≃* edgeGroup s) ↔ Set.Subsingleton {x | D.Bare x} :=
  (image_isomorphic_iff (edgeAction s)).trans (edgeAction_injective s)

end DGraph

end
end Xu
