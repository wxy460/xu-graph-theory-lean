import XuGraph.Chapter03.MinorModels

namespace Xu.UGraph
open Set
variable {V W A E F D : Type*} {G : UGraph V E} {H : UGraph W F} {K : UGraph A D}

theorem Preserves.adj {φ : W ↪ V} {j : F ↪ E} (p : H.Preserves G φ j)
    {a b : W} (h : H.Adj a b) : G.Adj (φ a) (φ b) :=
  let ⟨d,q⟩ := h
  ⟨j d,p.edge q⟩

theorem MinorModel.lift {B : A → Set W} (m : H.MinorModel K B) {φ : W ↪ V} {j : F ↪ E}
    (p : H.Preserves G φ j) : G.MinorModel K (fun i => φ '' B i) := by
  refine ⟨fun i => (m.nonempty i).image _,fun i => (m.joined i).image
    (fun _ _ h => .inr (p.adj h)),?_,?_⟩
  · rintro i k _ ⟨v,h,rfl⟩ ⟨w,l,r⟩
    obtain rfl := φ.injective r
    exact m.unique h l
  intro i k h
  obtain ⟨u,a,v,b,d⟩ := m.links h
  exact ⟨_,mem_image_of_mem _ a,_,mem_image_of_mem _ b,p.adj d⟩

theorem Joined.preimage (φ : V → W)
    (q : ∀ w, G.Joined (φ ⁻¹' {w})) (edge : ∀ a b, H.Adj a b →
      ∃ x y, G.Adj x y ∧ φ x = a ∧ φ y = b)
    {T : Set W} (t : H.Joined T) : G.Joined (φ ⁻¹' T) := by
  intro P k a i b j r
  let Q (w : W) := ∃ z, φ z = w ∧ P z
  have f (w : W) (h : w ∈ T) (x : V) (p : φ x = w) : Q w ↔ P x := by
    refine ⟨?_,fun m => ⟨_,p,m⟩⟩
    rintro ⟨y,v,g⟩
    apply q w P _ y v x p g
    exact fun u l z m => k u ((show φ u = w from l).symm ▸ h : φ u ∈ T)
      z ((show φ z = w from m).symm ▸ h : φ z ∈ T)
  have d : H.StableOn T Q := by
    intro x u y v g
    obtain ⟨w,z,l,m,n⟩ := edge x y g
    rw [f x u w m,f y v z n]
    exact k _ (show φ w ∈ T from m.symm ▸ u) _ (show φ z ∈ T from n.symm ▸ v) l
  exact (f _ j b rfl).mp (t Q d _ i _ j ⟨a,rfl,r⟩)

theorem identify_fiber {x y : V} (n : x ≠ y) (p : G.Adj x y) (v : {v // v ≠ y}) :
    G.Joined (identifyEnds n ⁻¹' {v}) := by
  by_cases k : x = v.val
  · have q : identifyEnds n ⁻¹' {v} = {x,y} := by
      ext z
      change identifyEnds n z = v ↔ z = x ∨ z = y
      by_cases o : z = y
      · subst z
        exact iff_of_true ((identify_self _).trans (Subtype.ext k)) (.inr rfl)
      rw [identify_other _ o,Subtype.ext_iff]
      simp [o,k]
    rw [q]
    exact (G.robust_pair p).2.1
  have q : identifyEnds n ⁻¹' {v} = {v.val} := by
    ext z
    change identifyEnds n z = v ↔ z = v.val
    by_cases o : z = y
    · subst z;rw [identify_self,Subtype.ext_iff];exact iff_of_false k (Ne.symm v.property)
    rw [identify_other _ o,Subtype.ext_iff]
  rw [q]
  exact .singleton G _

theorem MinorModel.expand {x y : V} {e : E} (n : x ≠ y) (p : G.ends e = s(x,y))
    {B : A → Set {v // v ≠ y}} (m : (G.contractEdge e n p).MinorModel K B) :
    G.MinorModel K (fun i => identifyEnds n ⁻¹' B i) := by
  have k (u v) (a : (G.contractEdge e n p).Adj u v) :
      ∃ i j, G.Adj i j ∧ identifyEnds n i = u ∧ identifyEnds n j = v := by
    obtain ⟨i,j,d,_,r,s,t⟩ := (contract_adj n p _ _).mp a
    exact ⟨i,j,⟨d,r⟩,s,t⟩
  have f : Function.Surjective (identifyEnds n) := fun v => ⟨v.val,identify_val n v⟩
  refine ⟨fun i => (m.nonempty i).preimage f,fun i => (m.joined i).preimage _
    (identify_fiber n ⟨e,p⟩) k,fun a b => m.unique a b,?_⟩
  intro i j h
  obtain ⟨u,s,v,t,g⟩ := m.links h
  obtain ⟨a,b,l,rfl,rfl⟩ := k u v g
  exact ⟨a,s,b,t,l⟩

theorem MinorOf.model (m : H.MinorOf G) : ∃ B, G.MinorModel H B := by
  induction m with
  | @sub _ _ _ φ _ p =>
    refine ⟨fun v => {φ v},fun i => singleton_nonempty _,fun i => .singleton _ _,?_,
      fun h => ⟨_,rfl,_,rfl,p.adj h⟩⟩
    intro i j x a b
    exact φ.injective ((show x = φ i from a).symm.trans b)
  | contract n p _ ih =>
    obtain ⟨_,b⟩ := ih
    exact ⟨_,MinorModel.expand n p b⟩

theorem minor_iff_model [Finite V] (s : H.Simple) :
    G.ContainsMinor H ↔ ∃ B, G.MinorModel H B :=
  ⟨MinorOf.model,fun ⟨_,m⟩ => m.minor s⟩

end Xu.UGraph
