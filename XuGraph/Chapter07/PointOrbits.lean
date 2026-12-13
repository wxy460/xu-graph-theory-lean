import XuGraph.Chapter07.PointGroup

namespace Xu
open Finset
open scoped Classical
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F} {k m n : ℕ}
  {x y z : V} {e a : E}

def PointSimilar (R : V → V → Prop) (x y : V) : Prop := ∃ p : relGroup R, p.val x = y

def PointTransitive (R : V → V → Prop) : Prop := ∀ x y, PointSimilar R x y

def pointOrbit (R : V → V → Prop) (x : V) : Set V := {y | PointSimilar R x y}

def BiTransitive (R : V → V → Prop) : Prop :=
  ∃ x y, ¬PointSimilar R x y ∧ pointOrbit R x ∪ pointOrbit R y = Set.univ

abbrev DGraph.VertexTransitive (D : DGraph V E) := PointTransitive D.Arc
abbrev UGraph.VertexTransitive (G : UGraph V E) := PointTransitive G.Adj

variable {R : V → V → Prop} {S : W → W → Prop}

theorem PointSimilar.refl (x : V) : PointSimilar R x x := ⟨1,rfl⟩

theorem PointSimilar.symm (h : PointSimilar R x y) : PointSimilar R y x := by
  obtain ⟨p,rfl⟩ := h
  exact ⟨p⁻¹,p.val.symm_apply_apply _⟩

theorem PointSimilar.trans (a : PointSimilar R x y) (b : PointSimilar R y z) :
    PointSimilar R x z := by
  obtain ⟨p,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  exact ⟨q*p,rfl⟩

theorem point_equivalence (R : V → V → Prop) : Equivalence (PointSimilar R) :=
  ⟨PointSimilar.refl,PointSimilar.symm,PointSimilar.trans⟩

theorem orbit_eq : pointOrbit R x = pointOrbit R y ↔ PointSimilar R x y :=
  ⟨fun h => (show y ∈ pointOrbit R x from h.symm ▸ (show y ∈ pointOrbit R y from
      PointSimilar.refl y)),
    fun h => Set.ext fun _ => ⟨PointSimilar.trans h.symm,PointSimilar.trans h⟩⟩

theorem orbits_partition (R : V → V → Prop) (x y : V) :
    pointOrbit R x = pointOrbit R y ∨ Disjoint (pointOrbit R x) (pointOrbit R y) := by
  by_cases h : PointSimilar R x y
  · exact .inl (orbit_eq.mpr h)
  exact .inr (Set.disjoint_left.mpr fun _ i j => h (PointSimilar.trans i (PointSimilar.symm j)))

theorem transitive_iff_orbit (R : V → V → Prop) :
    PointTransitive R ↔ ∀ x, pointOrbit R x = Set.univ :=
  ⟨fun t x => Set.eq_univ_iff_forall.mpr (t x),fun t x => Set.eq_univ_iff_forall.mp (t x)⟩

theorem BiTransitive.not_single (h : BiTransitive R) : ¬PointTransitive R := by
  obtain ⟨x,y,n,_⟩ := h
  exact fun p => n (p x y)

theorem similar_congr {T : V → V → Prop} (h : relGroup R = relGroup T) :
    PointSimilar R x y ↔ PointSimilar T x y := by
  unfold PointSimilar
  rw [h]

theorem transitive_congr {T : V → V → Prop} (h : relGroup R = relGroup T) :
    PointTransitive R ↔ PointTransitive T :=
  forall_congr' fun _ => forall_congr' fun _ => similar_congr h

theorem PointTransitive.via (h : PointTransitive R) (e : V ≃ W)
    (f : ∀ x y, R x y ↔ S (e x) (e y)) : PointTransitive S := by
  intro a b
  obtain ⟨x,rfl⟩ := e.surjective a
  obtain ⟨y,rfl⟩ := e.surjective b
  obtain ⟨p,rfl⟩ := h x y
  exact ⟨relGroupIso e f p,by change e.permCongr p.val (e x) = _;simp⟩

theorem LooplessRel.transitive_iff (P : LooplessRel V) :
    P.VertexTransitive ↔ PointTransitive P.adj :=
  ⟨fun h x y => let ⟨p,a,e⟩ := h x y; ⟨⟨p,a⟩,e⟩,
    fun h x y => let ⟨p,e⟩ := h x y; ⟨p.val,p.property,e⟩⟩

theorem LooplessRel.transitive_complement (P : LooplessRel V) :
    P.VertexTransitive ↔ P.complement.VertexTransitive := by
  rw [P.transitive_iff,P.complement.transitive_iff]
  exact transitive_congr P.complement_group

def inducedRel (R : V → V → Prop) (U : Set V) (x y : U) := R x.val y.val

theorem orbit_transitive (R : V → V → Prop) (x : V) :
    PointTransitive (inducedRel R (pointOrbit R x)) := by
  intro u v
  obtain ⟨p,t⟩ := PointSimilar.trans (PointSimilar.symm u.property) v.property
  have m (z : V) : p.val z ∈ pointOrbit R x ↔ z ∈ pointOrbit R x :=
    ⟨fun a => PointSimilar.trans a (PointSimilar.symm ⟨p,rfl⟩),
      fun a => PointSimilar.trans a ⟨p,rfl⟩⟩
  exact ⟨⟨p.val.subtypePerm m,fun a b => p.property a b⟩,Subtype.ext t⟩

end
end Xu
