import XuGraph.Chapter03.PolyhedralDegrees

namespace Xu

inductive Solid where
  | tetrahedron
  | cube
  | octahedron
  | dodecahedron
  | icosahedron
  deriving DecidableEq, Fintype, Repr

namespace Solid
def signature : Solid → ℕ × ℕ × ℕ × ℕ × ℕ
  | tetrahedron => (3,3,4,6,4)
  | cube => (4,3,8,12,6)
  | octahedron => (3,4,6,12,8)
  | dodecahedron => (5,3,20,30,12)
  | icosahedron => (3,5,12,30,20)

theorem distinct : Function.Injective signature := by
  intro i j
  cases i <;> cases j <;> decide

theorem five : Fintype.card Solid = 5 := by decide

theorem arithmetic {v e f h k : ℕ} (a : v+f = e+2) (b : h*f = 2*e) (c : k*v = 2*e)
    (m : 3 ≤ h ∧ h ≤ 5 ∧ 3 ≤ k ∧ k ≤ 5) :
    ∃ S : Solid, S.signature = (h,k,v,e,f) := by
  obtain ⟨x,y,z,t⟩ := m
  interval_cases h <;> interval_cases k <;> first | omega | skip
  · exact ⟨tetrahedron,by simp [signature];omega⟩
  · exact ⟨octahedron,by simp [signature];omega⟩
  · exact ⟨icosahedron,by simp [signature];omega⟩
  · exact ⟨cube,by simp [signature];omega⟩
  exact ⟨dodecahedron,by simp [signature];omega⟩
end Solid

namespace UGraph.Representation
variable {V E : Type*} {G : UGraph V E} [Fintype V] [Fintype E] [DecidableEq V]
  {R : G.PlaneGraph} {h k : ℕ}

theorem Plato.classify (p : R.Plato h k) :
    ∃! S : Solid, S.signature = (h,k,G.order,G.size,R.faceCount) := by
  obtain ⟨S,m⟩ := Solid.arithmetic p.1.euler p.edges.1 p.edges.2 p.bounds
  exact ⟨S,m,fun _ e => Solid.distinct (e.trans m.symm)⟩

end UGraph.Representation
end Xu
