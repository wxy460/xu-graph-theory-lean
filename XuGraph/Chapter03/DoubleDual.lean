import XuGraph.Chapter03.DoubleRegions
import XuGraph.Chapter03.DualDimensions

namespace Xu.UGraph.Representation
open Set
noncomputable section
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E] (R : G.PlaneGraph)
    [Finite R.Face]

theorem double_count (A : R.dual.PlaneGraph) (g : G.Connected) :
    A.faceCount = G.order := by
  letI := Fintype.ofFinite R.Face
  have u := R.euler g
  have v := A.euler R.dual_connected
  rw [R.dual_order,R.dual_size] at v
  omega

theorem double_loop (A : R.dual.PlaneGraph) (e : E) : A.dual.Loop e ↔ G.Loop e := by
  classical
  rw [A.dual_loop,A.bridge_single,← R.dual_even_cut,even_single]

theorem double_ends (A : R.dual.PlaneGraph) (f : V ≃ A.Face)
    (i : ∀ e x, G.Inc e x → e ∈ A.boundary (f x)) (e : E) :
    A.dual.ends e = (G.ends e).map f := by
  rw [← G.at_pair e,Sym2.map_mk]
  have a := (A.dual_inc _ _).mpr (i e _ (G.half_mem e false))
  have b := (A.dual_inc _ _).mpr (i e _ (G.half_mem e true))
  by_cases d : G.startAt e = G.finishAt e
  · have h := (R.double_loop A e).mpr (by rw [Loop,← G.at_pair,Sym2.mk_isDiag_iff];exact d)
    obtain ⟨y,r⟩ := Inc.other_end a
    rw [Loop,r,Sym2.mk_isDiag_iff] at h
    rw [r,← h,← d]
    rfl
  exact (Sym2.mem_and_mem_iff (f.injective.ne d)).mp ⟨a,b⟩

theorem Routing.bijection {T : (G.subdivide univ).PlaneGraph} {Q : T.frame.PlaneGraph}
    {S : (R.dual.subdivide univ).PlaneGraph} {φ : R.Face ≃ T.Face}
    (r : Routing Q S φ) (g : G.Connected) :
    ∃ f : V ≃ S.folded.Face, (∀ x, Q.point (.inl (.inl x)) ∈ (f x).points) ∧
      ∀ e, S.folded.dual.ends e = (G.ends e).map f := by
  letI := S.folded.faces_finite
  letI := Fintype.ofFinite S.folded.Face
  let a : V → S.folded.Face := fun x => Region.atPoint (r.old_out x)
  have m (x : V) : Q.point (.inl (.inl x)) ∈ (a x).points := Region.contains _
  have d := R.double_count S.folded g
  have k : Function.Surjective a := by
    intro Y
    by_cases h : 2 ≤ S.folded.faceCount
    · obtain ⟨x,u⟩ := r.covers h Y
      exact ⟨x,(a x).eq_of_mem Y (m x) u⟩
    have t := S.folded.faces_positive
    have c : Nat.card S.folded.Face = 1 := show S.folded.faceCount = 1 by omega
    exact ⟨G.vertices.some,(Nat.card_eq_one_iff_unique.mp c).1.elim _ _⟩
  have v : Function.Bijective a := (Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨k,by rw [← Nat.card_eq_fintype_card (α := S.folded.Face)];exact d.symm⟩
  exact ⟨Equiv.ofBijective a v,m,R.double_ends _ _ (fun _ x => r.old_inc (m x))⟩

theorem double_drawing (g : G.Connected) :
    ∃ (A : R.dual.PlaneGraph) (f : V ≃ A.Face), ∀ e, A.dual.ends e = (G.ends e).map f := by
  obtain ⟨T,φ,k,h,m⟩ := R.ready_frame
  obtain ⟨Q,d⟩ := T.make_frame k
  obtain ⟨S,b,t⟩ := d.routed φ h m
  obtain ⟨f,_,l⟩ := Routing.bijection R (show Routing Q S φ from ⟨b,t⟩) g
  exact ⟨S.folded,f,l⟩

theorem double_iff : (∃ A : R.dual.PlaneGraph, G.Isomorphic A.dual) ↔ G.Connected := by
  constructor
  · rintro ⟨A,h⟩
    exact R.reverse_requires_connected A h.symm
  intro g
  obtain ⟨A,f,l⟩ := R.double_drawing g
  exact ⟨A,⟨f,Equiv.refl E,l⟩⟩

end
end Xu.UGraph.Representation
