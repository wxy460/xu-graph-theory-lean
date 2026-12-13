import XuGraph.Chapter07.PermutationSum

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

namespace UGraph
open Sum

def coproduct (G : UGraph V E) (H : UGraph W F) : UGraph (V ⊕ W) (E ⊕ F) where
  vertices := G.vertices.map inl
  ends
    | .inl u => (G.ends u).map inl
    | .inr v => (H.ends v).map inr

theorem coproduct_side {x y} (a : (G.coproduct H).Adj x y) : x.isLeft = y.isLeft := by
  obtain ⟨e,h⟩ := a
  cases e with
  | inl e =>
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective (G.ends e)
    change s(u,v) = _ at he
    simp only [coproduct,← he,Sym2.map_mk,Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  | inr e =>
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective (H.ends e)
    change s(u,v) = _ at he
    simp only [coproduct,← he,Sym2.map_mk,Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem coproduct_left (G : UGraph V E) (H : UGraph W F) (x y : V) :
    (G.coproduct H).Adj (inl x) (inl y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨e|e,h⟩
    · exact ⟨e,Sym2.map.injective inl_injective (f := @inl V W) h⟩
    obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective (H.ends e)
    simp [coproduct,← he] at h
  rintro ⟨e,h⟩
  exact ⟨inl e,congrArg (Sym2.map inl) h⟩

theorem coproduct_right (G : UGraph V E) (H : UGraph W F) (x y : W) :
    (G.coproduct H).Adj (inr x) (inr y) ↔ H.Adj x y := by
  constructor
  · rintro ⟨e|e,h⟩
    · obtain ⟨⟨u,v⟩,he⟩ := Sym2.mk_surjective (G.ends e)
      simp [coproduct,← he] at h
    exact ⟨e,Sym2.map.injective inr_injective (f := @inr V W) h⟩
  rintro ⟨e,h⟩
  exact ⟨inr e,congrArg (Sym2.map inr) h⟩

theorem component_const {U : Type*} {R : U → U → Prop} (f : U → V ⊕ W)
    (a : ∀ x y, R x y → (G.coproduct H).Adj (f x) (f y)) {x y : U}
    (c : Relation.ReflTransGen R x y) : (f x).isLeft = (f y).isLeft := by
  induction c with
  | refl => rfl
  | tail _ e ih => exact ih.trans (coproduct_side (a _ _ e))

theorem keep_sides (s : G.Simple) (t : H.Simple) (c : G.Connected) (d : H.Connected)
    (n : ¬ G.Isomorphic H) (p : Equiv.Perm (V ⊕ W)) (hp : p ∈ (G.coproduct H).pointGroup) :
    ∀ z, (p z).isLeft = z.isLeft := by
  let u := G.vertices.some
  let v := H.vertices.some
  have l (x : V) : (p (inl x)).isLeft = (p (inl u)).isLeft :=
    component_const (p ∘ inl) (fun i j r => (hp _ _).mp ((G.coproduct_left H i j).mpr r)) (c x u)
  have r (y : W) : (p (inr y)).isLeft = (p (inr v)).isLeft :=
    component_const (p ∘ inr) (fun i j a => (hp _ _).mp ((G.coproduct_right H i j).mpr a)) (d y v)
  have ne : (p (inl u)).isLeft ≠ (p (inr v)).isLeft := by
    intro b
    have all (z : V ⊕ W) : z.isLeft = (p (inr v)).isLeft := by
      obtain ⟨x|y,rfl⟩ := p.surjective z
      · exact (l x).trans b
      exact r y
    exact (by decide : true ≠ false) ((all (inl u)).trans (all (inr v)).symm)
  by_cases lu : (p (inl u)).isLeft = true
  · have rv : (p (inr v)).isLeft = false := by simpa [lu] using ne.symm
    rintro (x|y)
    · exact (l x).trans lu
    exact (r y).trans rv
  have lu' : (p (inl u)).isLeft = false := Bool.eq_false_iff.mpr lu
  have rv : (p (inr v)).isLeft = true := by simpa [lu'] using ne.symm
  obtain ⟨q,hq⟩ := on_summand p inl inr inl_injective inr_injective
    (fun x => ⟨_,(inr_getRight _ (isLeft_eq_false.mp ((l x).trans lu'))).symm⟩) (by
      intro y
      obtain ⟨x|w,h⟩ := p.surjective (inr y)
      · exact ⟨x,h⟩
      have b := (r w).trans rv
      simp [h] at b)
  exfalso
  apply n
  apply (iso_iff s.2 t.2).mpr
  refine ⟨q,fun i j => ?_⟩
  rw [← G.coproduct_left H, hp (inl i) (inl j), hq, hq, coproduct_right]

theorem coproduct_group (s : G.Simple) (t : H.Simple) (c : G.Connected) (d : H.Connected)
    (n : ¬ G.Isomorphic H) :
    (G.coproduct H).pointGroup = permSum G.pointGroup H.pointGroup :=
  PermSum.group_eq False (G.coproduct_left H) (G.coproduct_right H)
    (fun _ _ => iff_false_intro fun a => (by decide : true ≠ false) (coproduct_side a))
    (fun _ _ => iff_false_intro fun a => (by decide : false ≠ true) (coproduct_side a))
    (keep_sides s t c d n)

end UGraph

end
end Xu
