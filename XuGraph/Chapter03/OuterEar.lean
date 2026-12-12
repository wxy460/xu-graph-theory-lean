import XuGraph.Chapter03.FacialTriangle

namespace Xu.UGraph
open Set
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {K : UGraph W F} {x : V}

theorem Planar.in_face [Finite V] [Finite E] [Finite W] [Finite F] {R : K.PlaneGraph}
    (U : R.Face) (φ : V ↪ Option W)
    (m : ∀ u v : V, u ≠ v → G.Adj u v → ∀ a b, φ u = some a → φ v = some b → K.Adj a b)
    (j : ∀ u v : V, G.Adj u v → φ u = none → ∀ b, φ v = some b → R.touches U b) :
    G.Planar := by
  obtain ⟨T,h,_,t⟩ := R.prepare_faces
  obtain ⟨D,d⟩ := t U
  apply Planar.of_star (h.marked (U := D)) none φ
  intro a b n p
  cases l : φ a with
  | none =>
    cases r : φ b with
    | none => exact (n (φ.injective (l.trans r.symm))).elim
    | some w => exact .inr ⟨.inl rfl,Representation.mark_share (d w (j _ _ p l w r))⟩
  | some u =>
    cases r : φ b with
    | none => exact .inr ⟨.inr rfl,(Representation.mark_share (d u (j _ _ (G.adj_symm p) r u l))).symm⟩
    | some w =>
      obtain ⟨e,i⟩ := m _ _ n p u w l r
      exact .inl ⟨e,congrArg (Sym2.map some) i⟩

def addBack (x : V) : Option V ↪ Option (Option {v // v ≠ x}) where
  toFun
    | none => some none
    | some y => if p : y = x then none else some (some ⟨y,p⟩)
  inj' := by
    rintro (_|u) (_|v) k
    · rfl
    · dsimp only at k; split at k <;> cases k
    · dsimp only at k; split at k <;> cases k
    dsimp only at k
    split at k <;> split at k
    · exact congrArg some ((by assumption : u = x).trans (by assumption : v = x).symm)
    · contradiction
    · contradiction
    exact congrArg some (congrArg Subtype.val (Option.some.inj (Option.some.inj k)))

theorem addBack_some {u : Option V} {a : Option {v // v ≠ x}} (m : addBack x u = some a) :
    u = a.map Subtype.val := by
  cases u with
  | none => obtain rfl : none = a := Option.some.inj m; rfl
  | some u =>
    by_cases e : u = x
    · simp [addBack,e] at m
    have l : some (⟨u,e⟩ : {v // v ≠ x}) = a := Option.some.inj ((dif_neg e).symm.trans m)
    subst a
    rfl

variable {H : UGraph {v // v ≠ x} F} {y z : {v // v ≠ x}}

theorem aside_apex (h : G.Joined (aside x y.val z.val))
    (p : ∀ a b : {v // v ≠ x}, G.Adj a.val b.val → H.Adj a b) :
    H.apex.Joined (aside none (some y) (some z)) := by
  intro P f
  let Q := fun v => ∀ j : v ≠ x, P (some ⟨v,j⟩)
  have b {v : V} (m : v ∈ aside x y.val z.val) (k : v ≠ x) :
      some (⟨v,k⟩ : {v // v ≠ x}) ∈ aside none (some y) (some z) :=
    ⟨by simp,fun e => m.2.1 (congrArg Subtype.val (Option.some.inj e)),
      fun e => m.2.2 (congrArg Subtype.val (Option.some.inj e))⟩
  have t : G.StableOn (aside x y.val z.val) Q := by
    intro i m j n a
    have e := f _ (b m m.1) _ (b n n.1) ((H.apex_adj _ _).mpr (p _ _ a))
    exact ⟨fun l _ => e.mp (l m.1),fun l _ => e.mpr (l n.1)⟩
  have c (v : {w // w ≠ x}) (m : some v ∈ aside none (some y) (some z)) :
      v.val ∈ aside x y.val z.val :=
    ⟨v.property,fun e => m.2.1 (congrArg some (Subtype.ext e)),
      fun e => m.2.2 (congrArg some (Subtype.ext e))⟩
  rintro (_|v) i (_|w) j d
  · exact d
  · exact (i.1 rfl).elim
  · exact (j.1 rfl).elim
  exact h Q t _ (c v i) _ (c w j) (fun _ => d) w.property

theorem outer_add_back [Finite V] [Finite E] [Finite F] (s : H.Simple)
    (m : H.Adj y z) (h : G.Joined (aside x y.val z.val))
    (p : ∀ a b : {v // v ≠ x}, G.Adj a.val b.val → H.Adj a b)
    (q : ∀ w, G.Adj x w → w = y.val ∨ w = z.val)
    (o : H.Outerplanar) : G.Outerplanar := by
  obtain ⟨R⟩ := o.apex
  obtain ⟨U,a,b,c⟩ := R.face_of_triangle (apex_simple s) (H.apex_link y)
    ((H.apex_adj _ _).mpr m) (H.apex.adj_symm (H.apex_link z)) (aside_apex h p)
  apply outer_of_apex
  apply Planar.in_face U (addBack x)
  · intro u v n d i j l r
    rw [addBack_some l,addBack_some r] at d n
    cases i <;> cases j
    · exact (n rfl).elim
    · exact H.apex_link _
    · exact H.apex.adj_symm (H.apex_link _)
    exact (H.apex_adj _ _).mpr (p _ _ ((G.apex_adj _ _).mp d))
  intro u v d l i r
  have u' : u = some x := by
    cases u with
    | none => contradiction
    | some w =>
      by_cases e : w = x
      · exact congrArg some e
      simp [addBack,e] at l
  rw [u',addBack_some r] at d
  cases i with
  | none => exact a
  | some w =>
    rcases q w.val ((G.apex_adj _ _).mp d) with k|k
    · rwa [show w = y from Subtype.ext k]
    rwa [show w = z from Subtype.ext k]

end
end Xu.UGraph
