import XuGraph.Chapter03.FrameSides

namespace Xu.UGraph.Representation
open Set unitInterval
noncomputable section
variable {V E A F : Type*} {G : UGraph V E} {H : UGraph A F} {Q : H.PlaneGraph}

def arm : Pieces (univ : Set E) → E × Bool
  | .inl i => (i.property trivial).elim
  | .inr i => (i.1.val,i.2)

theorem arm_half (i : Pieces (univ : Set E)) : half (arm i).1 (arm i).2 = i := by
  rcases i with i|⟨⟨e,_⟩,b⟩
  · exact (i.property trivial).elim
  rfl

theorem draw_parts [Fintype E] [Finite A] [Finite F] (a : Q.Accessible)
    (φ : HalfVertices V E ↪ A) (P : Q.Face → A) (W : E → Bool → Q.Face)
    (h : ∀ U, Q.touches U (P U))
    (u : ∀ e b, P (W e b) = φ (.inl (G.endAt e b)))
    (m : ∀ e b, Q.touches (W e b) (φ (mark V e))) :
    ∃ S : (G.subdivide univ).PlaneGraph, (∀ x, S.point x = Q.point (φ x)) ∧
      ∀ e b, S.openArc (half e b) ⊆ (W e b).points := by
  classical
  let J := Pieces (univ : Set E)
  letI := Fintype.ofFinite J
  let U (i : J) := W (arm i).1 (arm i).2
  let y (i : J) := φ (mark V (arm i).1)
  let x (i : J) : HalfVertices V E := .inl (G.endAt (arm i).1 (arm i).2)
  have l (i : J) : P (U i) = φ (x i) := u _ _
  have n (i : J) : P (U i) ≠ y i := by
    rw [l];exact φ.injective.ne Sum.inl_ne_inr
  obtain ⟨p,g,d⟩ := make_wires Q.compact.isClosed P U y n Finset.univ Q a Subset.rfl
    (fun L _ k b => (L.outside b k).elim) h (fun _ => m _ _)
  let r := φ.trans Q.point
  let q (i : J) : Path (r (x i)) (r (mark V (arm i).1)) :=
    (p i).cast (congrArg Q.point (l i).symm) rfl
  have v (i : J) (t : I) (j : t ∈ Ioo (0 : I) 1) (z : HalfVertices V E) :
      q i t ≠ r z := fun k => ((g i (Finset.mem_univ _)).2.1 t j).2
        (show q i t ∈ Q.carrier by rw [k];exact Q.vertex_mem _)
  let S : (G.subdivide univ).PlaneGraph := {
    point := r
    first := x
    last i := mark V (arm i).1
    endpoints := fun i => (G.half_ends _ _).symm.trans (congrArg (G.subdivide univ).ends (arm_half i))
    curve := q
    avoids := v
    unique := by
      intro i t ht j s k
      by_cases e : i = j
      · subst j;exact ⟨rfl,(g i (Finset.mem_univ _)).1 k⟩
      rcases split_time s with rfl|rfl|w
      · exact (v i t ht _ (k.trans (q j).source)).elim
      · exact (v i t ht _ (k.trans (q j).target)).elim
      exact (d i (Finset.mem_univ _) j (Finset.mem_univ _) e t ht s w k).elim }
  refine ⟨S,fun _ => rfl,?_⟩
  rintro e b _ ⟨t,j,rfl⟩
  exact ((g (half e b) (Finset.mem_univ _)).2.1 t j).1

variable [Finite V] [Fintype E] {R : G.PlaneGraph} {T : (G.subdivide univ).PlaneGraph}
    {D : T.frame.PlaneGraph}

def pinMap (φ : R.Face ≃ T.Face) :
    HalfVertices R.Face E ↪ (HalfVertices V E ⊕ T.Face) where
  toFun := Sum.elim (fun U => .inr (φ U)) (fun e => .inl (.inr e))
  inj' := by
    rintro (U|e) (W|d) j
    · exact congrArg Sum.inl (φ.injective (Sum.inr.inj j))
    · contradiction
    · contradiction
    exact congrArg Sum.inr (Sum.inr.inj (Sum.inl.inj j))

theorem IsFrame.routed (w : T.IsFrame D) (φ : R.Face ≃ T.Face)
    (a : ∀ U x, R.touches U x → T.touches (φ U) (.inl x))
    (m : ∀ U e, e ∈ R.boundary U → T.touches (φ U) (mark V e)) :
    ∃ S : (R.dual.subdivide univ).PlaneGraph, (∀ x, S.point x = D.point (pinMap φ x)) ∧
      ∃ W : E → Bool → D.Face, (∀ e, W e false ≠ W e true) ∧
        ∀ e b, S.openArc (half e b) ⊆ (W e b).points := by
  letI := T.faces_finite
  obtain ⟨W,k,t⟩ := w.assign R φ a m
  obtain ⟨S,p,q⟩ := draw_parts (G := R.dual) w.access (pinMap φ)
    (fun U => .inr (U.parent w.sub)) W w.center
    (fun e b => congrArg Sum.inr (t e b).1) (fun e b => (t e b).2)
  exact ⟨S,p,W,k,q⟩

end
end Xu.UGraph.Representation
