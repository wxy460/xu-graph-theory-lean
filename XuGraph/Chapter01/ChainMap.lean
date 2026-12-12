import XuGraph.Chapter01.Chains

namespace Xu
variable {V E W F : Type*} {R : E → V → V → Prop} {T : F → W → W → Prop} {x y : V}

theorem Chain.first_tail (p : Chain R x y) : p.vertices = x :: p.vertices.tail := by
  cases p <;> rfl

theorem Chain.map_vertices (f : V → W)
    (step : ∀ ⦃e a b⦄, R e a b → ∃ g, T g (f a) (f b)) (p : Chain R x y) :
    ∃ q : Chain T (f x) (f y), q.vertices = p.vertices.map f ∧ q.length = p.length := by
  induction p with
  | nil => exact ⟨.nil _,rfl,rfl⟩
  | cons e h p ih =>
    obtain ⟨q,m,n⟩ := ih
    obtain ⟨g,hg⟩ := step h
    exact ⟨.cons g hg q,congrArg (List.cons _) m,congrArg Nat.succ n⟩

end Xu
