import XuGraph.Chapter03.Outerplanar

namespace Xu.UGraph
open Set Metric unitInterval
noncomputable section
variable {V E W F : Type*} {G : UGraph V E} {H : UGraph W F}

def sideBySide (G : UGraph V E) (H : UGraph W F) : UGraph (V ⊕ W) (E ⊕ F) :=
  ⟨letI := G.vertices;inferInstance,Sum.elim
    (fun e => Sym2.map Sum.inl (G.ends e)) (fun e => Sym2.map Sum.inr (H.ends e))⟩

namespace Representation

variable (R : G.PlaneGraph) (T : H.PlaneGraph) (s : Disjoint R.carrier T.carrier)

include s in
theorem distinct {x y : ℂ} (a : x ∈ R.carrier) (b : y ∈ T.carrier) : x ≠ y := by
  rintro rfl
  exact disjoint_left.mp s a b

def together (s : Disjoint R.carrier T.carrier) : (G.sideBySide H).PlaneGraph where
  point := ⟨Sum.elim R.point T.point,by
    rintro (x|x) (y|y) h
    · exact congrArg _ (R.point.injective h)
    · exact (R.distinct T s (R.vertex_mem x) (T.vertex_mem y) h).elim
    · exact (R.distinct T s (R.vertex_mem y) (T.vertex_mem x) h.symm).elim
    exact congrArg _ (T.point.injective h)⟩
  first := Sum.elim (Sum.inl ∘ R.first) (Sum.inr ∘ T.first)
  last := Sum.elim (Sum.inl ∘ R.last) (Sum.inr ∘ T.last)
  endpoints := by
    rintro (e|e)
    · exact congrArg (Sym2.map Sum.inl) (R.endpoints e)
    exact congrArg (Sym2.map Sum.inr) (T.endpoints e)
  curve := by
    rintro (e|e)
    · exact R.curve e
    exact T.curve e
  avoids := by
    rintro (e|e) t h (v|v)
    · exact R.avoids e t h v
    · exact R.distinct T s (R.edge_mem e t) (T.vertex_mem v)
    · exact (R.distinct T s (R.vertex_mem v) (T.edge_mem e t)).symm
    exact T.avoids e t h v
  unique := by
    rintro (e|e) t h (f|f) u m
    · exact (R.unique e t h f u m).imp_left (congrArg _)
    · exact (R.distinct T s (R.edge_mem e t) (T.edge_mem f u) m).elim
    · exact (R.distinct T s (R.edge_mem f u) (T.edge_mem e t) m.symm).elim
    exact (T.unique e t h f u m).imp_left (congrArg _)

theorem together_set (s : Disjoint R.carrier T.carrier) :
    (R.together T s).carrier = R.carrier ∪ T.carrier := by
  ext z
  constructor
  · rintro (⟨x|x,rfl⟩|h)
    · exact .inl (R.vertex_mem x)
    · exact .inr (T.vertex_mem x)
    obtain ⟨e|e,t,rfl⟩ := mem_iUnion.mp h
    · exact .inl (R.edge_mem e t)
    exact .inr (T.edge_mem e t)
  rintro ((⟨x,rfl⟩|h)|(⟨x,rfl⟩|h))
  · exact (R.together T s).vertex_mem (.inl x)
  · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
    exact (R.together T s).edge_mem (.inl e) t
  · exact (R.together T s).vertex_mem (.inr x)
  obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
  exact (R.together T s).edge_mem (.inr e) t

def AtSide (R : G.PlaneGraph) (g : ℂ → ℝ) (x y : V) :=
  (∀ z ∈ R.carrier, g z < 0) ∧ ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ R.carrierᶜ ∧
    0 ∈ S ∧ R.point x ∈ closure S ∧ R.point y ∈ closure S

variable [Finite V] [Finite E] [Finite W] [Finite F] {x y : V} {a b : W}

theorem toLeft (h : R.share x y) : ∃ L : G.PlaneGraph, L.AtSide Complex.re x y := by
  obtain ⟨U,u,v⟩ := h
  let A := R.turned U
  obtain ⟨r,k⟩ := A.compact.isBounded.subset_ball 0
  let d := max r ‖A.exterior.anchor‖
  have p : 0 ≤ d := (norm_nonneg _).trans (le_max_right _ _)
  have e : ‖(d : ℂ)‖ = d := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg p]
  have m : (d : ℂ) ∈ A.exterior.points := A.exterior.contains_far
    (k.trans (ball_subset_ball (by rw [e];exact le_max_left _ _)))
    (by rw [e];exact le_max_right _ _) A.exterior_spec
  let f := fun z : ℂ => z - (d : ℂ)
  have c : Continuous f := continuous_id.sub continuous_const
  have i : Function.Injective f := fun _ _ t => sub_left_inj.mp t
  refine ⟨A.map f c.continuousOn i.injOn,?_,f '' A.exterior.points,
    A.exterior.connected.isPreconnected.image _ c.continuousOn,?_,⟨_,m,sub_self _⟩,?_,?_⟩
  · rw [carrier_map]
    rintro _ ⟨z,l,rfl⟩
    have t := mem_ball.mp (k l)
    rw [dist_zero_right] at t
    rw [show f z = z - (d : ℂ) from rfl,Complex.sub_re,Complex.ofReal_re]
    exact sub_neg.mpr ((Complex.re_le_norm z).trans_lt (t.trans_le (le_max_left _ _)))
  · rw [carrier_map]
    rintro _ ⟨z,l,rfl⟩ ⟨w,j,t⟩
    exact A.exterior.outside l (i t ▸ j)
  · exact c.continuousOn.image_closure ⟨A.point x,R.turned_boundary U (R.vertex_mem x) u,rfl⟩
  exact c.continuousOn.image_closure ⟨A.point y,R.turned_boundary U (R.vertex_mem y) v,rfl⟩

theorem toRight (h : R.share x y) : ∃ L : G.PlaneGraph, L.AtSide (fun z => -z.re) x y := by
  obtain ⟨L,g,S,c,m,k,l,t⟩ := R.toLeft h
  refine ⟨L.map Neg.neg continuous_neg.continuousOn neg_injective.injOn,?_,Neg.neg '' S,
    c.image _ continuous_neg.continuousOn,?_,⟨_,k,neg_zero⟩,?_,?_⟩
  · rw [carrier_map]
    rintro _ ⟨z,a,rfl⟩
    simpa using g z a
  · rw [carrier_map]
    rintro _ ⟨z,u,rfl⟩ ⟨q,v,e⟩
    exact m u (neg_injective e ▸ v)
  · exact continuous_neg.continuousOn.image_closure ⟨L.point x,l,rfl⟩
  exact continuous_neg.continuousOn.image_closure ⟨L.point y,t,rfl⟩

omit [Finite V] [Finite E] in
theorem contact_line {K : Set ℂ} (k : IsClosed K) (U : Region K) (u : (0 : ℂ) ∈ U.points)
    {g : ℂ → ℝ} (c : Continuous g) (f : ∀ z : ℂ, g z = 0 → z ∈ U.points)
    (h : R.AtSide g x y) (p : ∀ z ∈ K, g z < 0 → z ∈ R.carrier) :
    R.point x ∈ closure U.points ∧ R.point y ∈ closure U.points := by
  obtain ⟨a,S,l,m,n,b,d⟩ := h
  have q : S ⊆ U.points ∪ {z | 0 < g z} := by
    apply l.subset_of_closure_inter_subset ((U.isOpen k).union (isOpen_lt continuous_const c))
      ⟨0,n,.inl u⟩
    rw [closure_union]
    rintro z ⟨t,i⟩
    rcases lt_trichotomy (g z) 0 with w|w|w
    · have e := t.resolve_right (fun j => w.not_ge (closure_minimal (fun _ r => le_of_lt r)
        (isClosed_le continuous_const c) j))
      exact .inl (U.closure_out k e (fun v => m i (p z v w)))
    · exact .inl (f z w)
    exact .inr w
  have r (v : V) (j : R.point v ∈ closure S) : R.point v ∈ closure U.points := by
    have z := closure_mono q j
    rw [closure_union] at z
    exact z.resolve_right (fun t => (a _ (R.vertex_mem v)).not_ge
      (closure_minimal (fun _ e => le_of_lt e) (isClosed_le continuous_const c) t))
  exact ⟨r x b,r y d⟩

theorem paired (h : R.share x y) (j : T.share a b) :
    ∃ (L : (G.sideBySide H).PlaneGraph) (U : L.Face), L.touches U (.inl x) ∧
      L.touches U (.inl y) ∧ L.touches U (.inr a) ∧ L.touches U (.inr b) := by
  obtain ⟨A,g⟩ := R.toLeft h
  obtain ⟨B,f⟩ := T.toRight j
  have d : Disjoint A.carrier B.carrier := disjoint_left.mpr
    (fun z m n => (g.1 z m).not_ge (neg_neg_iff_pos.mp (f.1 z n)).le)
  let L := A.together B d
  have e : L.carrier = A.carrier ∪ B.carrier := A.together_set B d
  have off (z : ℂ) (m : z.re = 0) : z ∉ L.carrier := by
    rw [e]
    rintro (i|i)
    · exact (g.1 z i).ne m
    exact (neg_neg_iff_pos.mp (f.1 z i)).ne m.symm
  let U : L.Face := Region.atPoint (off 0 rfl)
  have u : (0 : ℂ) ∈ U.points := Region.contains _
  have line (z : ℂ) (m : z.re = 0) : z ∈ U.points := by
    let φ := fun t : ℝ => (t : ℂ) * Complex.I
    have v : Continuous φ := Complex.continuous_ofReal.mul continuous_const
    apply U.maximal (isPreconnected_range v) _ (show (0 : ℂ) ∈ range φ from
      ⟨0,by simp [φ]⟩) u (show z ∈ range φ from ⟨z.im,by apply Complex.ext <;> simp [φ,m]⟩)
    rintro _ ⟨t,rfl⟩
    exact off _ (by simp [φ])
  obtain ⟨k,r⟩ := A.contact_line L.compact.isClosed U u Complex.continuous_re line g (by
    rw [e]
    rintro z (m|m) q
    · exact m
    exact (q.not_ge (neg_neg_iff_pos.mp (f.1 z m)).le).elim)
  obtain ⟨l,t⟩ := B.contact_line L.compact.isClosed U u Complex.continuous_re.neg
    (fun z m => line z (neg_eq_zero.mp m)) f (by
      rw [e]
      rintro z (m|m) q
      · exact ((g.1 z m).not_ge (neg_neg_iff_pos.mp q).le).elim
      exact m)
  exact ⟨L,U,k,r,l,t⟩

end Representation
end
end Xu.UGraph
