import XuGraph.Chapter07.CayleyMinimum

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

variable [Finite V] {E : Type*}

theorem finite_steps (h : HasModel R) :
    ∃ (Γ : Type u) (_ : Group Γ) (_ : Finite Γ) (S : Finset Γ),
      S.Nonempty ∧ 1 ∉ S ∧ ∃ f : V ≃ Γ, ∀ x y, R x y ↔ (f x)⁻¹ * f y ∈ S := by
  obtain ⟨Γ,gr,⟨m⟩⟩ := h
  haveI f := Finite.of_equiv V m.label
  letI := Fintype.ofFinite Γ
  refine ⟨Γ,gr,f,m.steps.carrier.toFinset,?_,?_,m.label,?_⟩
  · simpa using m.steps.nonempty
  · simpa using m.steps.excludes
  · simpa using m.step

theorem directed [Nonempty E] {D : DGraph V E} (s : D.Simple)
    (t : D.VertexTransitive) (sz : Nat.card V < 10) :
    ∃ (Γ : Type u) (_ : Group Γ) (_ : Finite Γ) (S : Finset Γ),
      S.Nonempty ∧ 1 ∉ S ∧ D.Isomorphic (digraph S) := by
  have l : ∀ x, ¬D.Arc x x := by
    rintro x ⟨e,h⟩
    apply s.1 e
    simp [DGraph.Loop,DGraph.tail,DGraph.head,h]
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨Γ,gr,f,S,a,b,p,h⟩ := finite_steps
    (below_ten t sz l ⟨D.tail e,D.head e,e,rfl⟩)
  refine ⟨Γ,gr,f,S,a,b,(DGraph.iso_iff s.2 (no_parallel _)).mpr ⟨p,fun x y => ?_⟩⟩
  rw [h,arc]

theorem undirected_iso [Nonempty E] {D : UGraph V E} (s : D.Simple)
    (t : D.VertexTransitive) (sz : Nat.card V < 10) :
    ∃ (Γ : Type u) (_ : Group Γ) (_ : Finite Γ) (S : Finset Γ) (b : 1 ∉ S) (z : invSet S = S),
      S.Nonempty ∧ D.Isomorphic (undirected S b z) := by
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨⟨u,v⟩,j⟩ := Sym2.mk_surjective (D.ends e)
  obtain ⟨Γ,gr,f,S,a,b,p,h⟩ := finite_steps
    (below_ten t sz (fun x => (D.toSimpleGraph s).loopless.irrefl x) ⟨u,v,e,j.symm⟩)
  have z : invSet S = S := by
    apply symmetric_iff.mp
    intro x y
    obtain ⟨i,rfl⟩ := p.surjective x
    obtain ⟨k,rfl⟩ := p.surjective y
    rw [arc,arc,← h,← h]
    exact D.adj_symm
  refine ⟨Γ,gr,f,S,b,z,a,(UGraph.iso_iff s.2 (UGraph.asGraph_simple _).2).mpr
    ⟨p,fun x y => ?_⟩⟩
  exact (h x y).trans (adj b z _ _).symm

end Cayley.Small

end
end Xu
