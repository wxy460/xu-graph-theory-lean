import XuGraph.Chapter05.RegularFactors

namespace Xu
open Finset
variable {V E : Type*} [DecidableEq V] {k : ℕ}

namespace DGraph
variable (D : DGraph V E) [Nonempty V]

theorem combine_halves {S : Finset E} (p : (Ports.graph D.tail D.head).Factor 1 S) :
    D.underlying.Factor 2 S := by
  intro v
  have a := p (Sum.inl v)
  have b := p (Sum.inr v)
  simp [UGraph.degreeOn,Ports.graph,UGraph.multiplicity] at a b
  simp only [UGraph.degreeOn,underlying,UGraph.multiplicity,Sym2.lift_mk,sum_add_distrib]
  simp [a,b]

variable [Fintype E]

theorem split_regular (r : D.Regular k) : (Ports.graph D.tail D.head).Regular k := by
  rintro (x|x)
  · simpa [UGraph.degree,Ports.graph,UGraph.multiplicity,outDegree] using (r x).1
  simpa [UGraph.degree,Ports.graph,UGraph.multiplicity,inDegree] using (r x).2

end DGraph

namespace UGraph
variable [Fintype V] [Fintype E] {G : UGraph V E}

theorem orient_regular (r : G.Regular (2*k)) :
    ∃ D : DGraph V E, G.IsOrientation D ∧ D.Regular k := by
  have ev : G.EvenGraph := fun x => ⟨k,by rw [r x,two_mul]⟩
  obtain ⟨D,h,b⟩ := G.even_iff_balanced_orientation.mp ev
  refine ⟨D,h,fun x => ?_⟩
  have a := r x
  unfold IsOrientation at h
  rw [← h,D.underlying_degree,DGraph.degree,b x] at a
  have e : D.outDegree x = D.inDegree x := b x
  omega

theorem two_factorable (p : 0 < k) (r : G.Regular (2*k)) : G.Factorable 2 := by
  haveI := G.vertices
  obtain ⟨D,h,t⟩ := orient_regular r
  obtain ⟨n,u,f,a⟩ := (Ports.sides D.tail D.head).one_factorable p (D.split_regular t)
  rw [← show D.underlying = G from h]
  exact ⟨n,u,f,fun i => D.combine_halves (a i)⟩

theorem two_factorable_iff (G : UGraph V E) :
    G.Factorable 2 ↔ ∃ k : ℕ, 0 < k ∧ G.Regular (2*k) := by
  refine ⟨fun h => ?_,fun ⟨_,p,r⟩ => two_factorable p r⟩
  obtain ⟨k,p,r⟩ := h.regular
  exact ⟨k,p,by rwa [mul_comm]⟩

theorem complete_odd (c : G.Complete) (p : 0 < k) (a : G.order = 2*k+1) :
    G.Factorable 2 :=
  two_factorable p fun x => by rw [G.complete_degree c x,a,Nat.add_sub_cancel]

end UGraph
end Xu
