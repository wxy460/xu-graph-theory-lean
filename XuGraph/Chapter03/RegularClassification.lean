import XuGraph.Chapter03.SurfaceScale

namespace Xu
open Space

noncomputable def Solid.surface (s : Solid) := s.standard.surface s.realized.1

theorem Solid.regular (s : Solid) : s.surface.Regular := s.standard.regular s.realized.1

namespace Space.Surface
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E] [DecidableEq V]
  {R : G.PlaneGraph} {r : Surface G R.dual}

def SimilarTo (r : Surface G R.dual) (s : Solid) : Prop :=
  ∃ i : G.Iso s.model, ∃ j : R.dual.Iso s.plane.dual, i.edge = j.edge ∧
    ∃ T : Vec ≃ₗ[ℝ] Vec, Orthogonal T ∧ ∃ t : ℝ, 0 < t ∧
      (∀ x, T (r.X x) = t • s.surface.X (i.vertex x)) ∧
      (∀ e, T (r.U e) = t • s.surface.U (i.edge e)) ∧
      ∀ f, T (r.N f) = t⁻¹ • s.surface.N (j.vertex f)

theorem Regular.classify (a : r.Regular) (p : R.Polyhedral) : ∃! s : Solid, r.SimilarTo s := by
  obtain ⟨h,k,q⟩ := a.plato p
  obtain ⟨s,d,_⟩ := q.classify
  have z := s.realized.1
  rw [Solid.h,Solid.k,d] at z
  obtain ⟨r',t,l,x,u,n⟩ := a.rescale q.flag_pair
  letI := R.faces_finite
  letI := s.plane.faces_finite
  letI := Fintype.ofFinite R.Face
  letI := Fintype.ofFinite s.plane.Face
  obtain ⟨i,j,m,_⟩ := q.correspondence z q.flag_pair.inhabited.some z.flag_pair.inhabited.some
  obtain ⟨T,o,x',u',n'⟩ := motion_of_iso r' s.standard q.flag_pair z.flag_pair q.bounds i j m
  refine ⟨s,⟨i,j,m,T,o,t,l,fun v => ?_,fun e => ?_,fun f => ?_⟩,?_⟩
  · change T (r.X v) = t • s.standard.X _
    rw [← x',x,map_smul,smul_inv_smul₀ l.ne']
  · change T (r.U e) = t • s.standard.U _
    rw [← u',u,map_smul,smul_inv_smul₀ l.ne']
  · change T (r.N f) = t⁻¹ • s.standard.N _
    rw [← n',n,map_smul,inv_smul_smul₀ l.ne']
  rintro y ⟨g,_⟩
  exact q.five.unique ⟨g⟩ ⟨i⟩

theorem five :
    Fintype.card Solid = 5 ∧ (∀ s : Solid, s.surface.Regular ∧ s.plane.Polyhedral) ∧
    (∀ s t : Solid, s.surface.SimilarTo t → s = t) ∧
    (∀ r : Surface G R.dual, r.Regular → R.Polyhedral → ∃! s : Solid, r.SimilarTo s) :=
  ⟨Solid.five,fun s => ⟨s.regular,s.realized.1.1⟩,fun _ _ a =>
    Solid.distinct_models ⟨a.choose⟩,fun _ a => a.classify⟩

end Space.Surface
end Xu
