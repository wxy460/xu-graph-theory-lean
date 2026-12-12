import XuGraph.Chapter03.Spokes
import XuGraph.Chapter03.PlanarSimplePart
import XuGraph.Chapter03.StraightReduction

namespace Xu.UGraph
open Set
universe u v
variable {V : Type u} {E : Type v} {G : UGraph V E} {R : G.PlaneGraph}

theorem keeps_adj {x y a b : V} (m : G.Adj a b) : (G.addEdge x y).Adj a b :=
  let ⟨e,h⟩ := m
  ⟨some e,h⟩

namespace Representation
variable [Finite V]

theorem extend_spokes (x : V) (S : Finset V) :
    ∀ {E : Type v} {G : UGraph V E} [Finite E] (R : G.PlaneGraph), R.Accessible →
    ∃ (F : Type v) (H : UGraph V F), Finite F ∧
      (∃ T : H.PlaneGraph, T.Accessible ∧ T.point = R.point ∧ R.carrier ⊆ T.carrier) ∧
      (∀ a b, G.Adj a b → H.Adj a b) ∧
      ∀ y ∈ S, x ≠ y → R.share x y → H.Adj x y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact fun R a => ⟨_,_,inferInstance,⟨R,a,rfl,Subset.rfl⟩,fun _ _ h => h,by simp⟩
  | @insert y S _ ih =>
    intro E G e R a
    by_cases k : x ≠ y ∧ R.share x y
    · obtain ⟨U,b,d,s,p⟩ := a.spoke k.1 k.2
      obtain ⟨F,H,f,⟨T,t,q,o⟩,z,w⟩ := ih U b
      refine ⟨F,H,f,⟨T,t,q.trans d,s.trans o⟩,fun _ _ h => z _ _ (keeps_adj h),?_⟩
      intro v m n i
      rcases Finset.mem_insert.mp m with rfl|m
      · exact z _ _ ⟨none,rfl⟩
      exact w _ m n (p v i)
    obtain ⟨F,H,f,b,z,w⟩ := ih R a
    refine ⟨F,H,f,b,z,fun v m n i => w _ ?_ n i⟩
    exact (Finset.mem_insert.mp m).resolve_left (by rintro rfl;exact k ⟨n,i⟩)

theorem Accessible.full_star [Finite E] (a : R.Accessible) (x : V) :
    ∃ (F : Type v) (H : UGraph V F), Finite F ∧ H.Planar ∧
      (∀ u v, G.Adj u v → H.Adj u v) ∧
      ∀ y, x ≠ y → R.share x y → H.Adj x y := by
  letI := Fintype.ofFinite V
  obtain ⟨F,H,f,⟨T,_⟩,h,k⟩ := extend_spokes x Finset.univ R a
  exact ⟨F,H,f,⟨T⟩,h,fun y => k _ (Finset.mem_univ y)⟩

end Representation

variable {W F : Type*} {H : UGraph W F}
variable [Finite V] [Finite E] [Finite W] [Finite F]

omit [Finite V] [Finite E] in
theorem Planar.of_loopless_adj (p : G.Planar) (φ : W ↪ V)
    (m : ∀ a b, a ≠ b → H.Adj a b → G.Adj (φ a) (φ b)) : H.Planar := by
  letI := Fintype.ofFinite W
  letI := Fintype.ofFinite F
  apply planar_iff_simple_parts.mpr
  intro D K _ s j
  exact p.of_adj s φ (fun a b h => m _ _ (distinct_adj s h) (j.adj h))

theorem Planar.of_star (a : R.Accessible) (x : V) (φ : W ↪ V)
    (m : ∀ u v, u ≠ v → H.Adj u v →
      G.Adj (φ u) (φ v) ∨ (φ u = x ∨ φ v = x) ∧ R.share (φ u) (φ v)) : H.Planar := by
  obtain ⟨D,K,d,p,j,k⟩ := a.full_star x
  apply p.of_loopless_adj φ
  intro u v n h
  rcases m u v n h with l|⟨l,r⟩
  · exact j _ _ l
  rcases l with rfl|rfl
  · exact k _ (φ.injective.ne n) r
  exact K.adj_symm (k _ (φ.injective.ne n.symm) r.symm)

end Xu.UGraph
