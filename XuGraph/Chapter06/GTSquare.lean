import XuGraph.Chapter06.FourCritical
import XuGraph.Chapter06.SmallTriangleFree
import XuGraph.Chapter03.PlanarBounds

namespace Xu.UGraph
open Set
open scoped Classical
variable {V E : Type*} {G : UGraph V E} {a b c d x y u v : V}

section
variable [Fintype V] [Fintype E]

theorem Critical.four_bound {k : ℕ} (t : G.Critical k) (l : 4 ≤ k) :
    5 * G.order ≤ 3 * G.size + 2 := by
  by_cases h : k = 4
  · subst k
    exact t.four_edges
  have r : G.order * 4 ≤ 2 * G.size := by
    rw [← G.handshaking,order,← Finset.card_univ,
      ← Finset.sum_const_nat (f := fun _ : V => (4 : ℕ)) (fun _ _ => rfl)]
    exact Finset.sum_le_sum fun x _ => le_trans (by omega : 4 ≤ k-1) (t.lower x)
  omega

theorem Representation.short_face (R : G.PlaneGraph)
    (h : 5 * G.order ≤ 3 * G.size + 2) :
    2 ≤ R.faceCount ∧ ∃ U, R.faceDegree U ≤ 4 := by
  have e := R.euler_components
  have c := G.components_pos
  refine ⟨by omega,?_⟩
  by_contra! s
  have := R.face_lower_sum (a := 5) s
  omega

end

namespace Representation
variable {R : G.PlaneGraph} {U : R.Face}

structure SquareOn (R : G.PlaneGraph) (U : R.Face) (a b c d : V) : Prop where
  ab : G.Adj a b
  bc : G.Adj b c
  cd : G.Adj c d
  da : G.Adj d a
  ac : a ≠ c
  bd : b ≠ d
  ta : R.touches U a
  tb : R.touches U b
  tc : R.touches U c
  td : R.touches U d

theorem SquareOn.next (h : R.SquareOn U a b c d) :
    R.SquareOn U b c d a :=
  ⟨h.bc,h.cd,h.da,h.ab,h.bd,h.ac.symm,h.tb,h.tc,h.td,h.ta⟩

theorem square_of_walk [Finite V] [Finite E] (s : G.Simple) (t : G.NoTriangle)
    (p : G.Walk a a) (h : p.IsCycle) (q : p.length ≤ 4)
    (w : ∀ e ∈ p.edges, e ∈ R.boundary U) :
    ∃ b c d, R.SquareOn U a b c d := by
  have low := G.simple_cycle_lower s p h
  cases p with
  | nil => contradiction
  | @cons _ b _ e ab p =>
    cases p with
    | nil => contradiction
    | @cons _ c _ f bc p =>
      cases p with
      | nil => contradiction
      | @cons _ d _ g cd p =>
        cases p with
        | nil => exact (t a b c ⟨e,ab⟩ (G.adj_symm ⟨g,cd⟩) ⟨f,bc⟩).elim
        | @cons _ x _ i da p =>
          have n : p.length = 0 := by
            simp only [Chain.length,Chain.edges,List.length_cons] at q
            unfold Chain.length
            omega
          have endp := p.zero_endpoints n
          subst x
          have nd := h.2.1
          simp only [Chain.vertices,List.tail_cons] at nd
          have eq : p.vertices = [a] := by
            cases p with
            | nil => rfl
            | cons => contradiction
          rw [eq] at nd
          simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
          simp only [Chain.edges,List.mem_cons] at w
          refine ⟨b,c,d,⟨e,ab⟩,⟨f,bc⟩,⟨g,cd⟩,⟨i,da⟩,Ne.symm nd.2.1.2,nd.1.2.1,?_,?_,?_,?_⟩
          · exact R.touches_of_inc (w e (.inl rfl)) (by simp [Inc,ab])
          · exact R.touches_of_inc (w e (.inl rfl)) (by simp [Inc,ab])
          · exact R.touches_of_inc (w g (.inr (.inr (.inl rfl)))) (by simp [Inc,cd])
          exact R.touches_of_inc (w g (.inr (.inr (.inl rfl)))) (by simp [Inc,cd])

theorem square [Fintype V] [Fintype E] (R : G.PlaneGraph)
    (s : G.Simple) (t : G.NoTriangle) (h : 5 * G.order ≤ 3 * G.size + 2) :
    ∃ U a b c d, R.SquareOn U a b c d := by
  obtain ⟨n,U,k⟩ := R.short_face h
  obtain ⟨a,p,hp,l,w⟩ := R.boundary_length n U
  exact ⟨U,a,square_of_walk s t p hp (l.trans k) w⟩

end Representation

end Xu.UGraph
