import XuGraph.Chapter07.LocalReach
import XuGraph.Chapter01.Distance

namespace Xu
noncomputable section

namespace LocalReach

variable {V E : Type*} {G : UGraph V E} {N : V → List V}

theorem distance (h : ∀ x y, y ∈ N x ↔ G.Adj x y) (k : ℕ) (x y : V) :
    y ∈ collect N k x ↔ G.distance x y ≤ k := by
  induction k generalizing x with
  | zero => simp [collect, UGraph.distance, Chain.distance_zero]; exact eq_comm
  | succ k ih =>
    rw [step h,UGraph.distance,Chain.distance_le_iff]
    constructor
    · rintro (rfl | ⟨z,⟨e,j⟩,t⟩)
      · exact ⟨.nil _,Nat.zero_le _⟩
      obtain ⟨p,w⟩ := Chain.distance_le_iff.mp ((ih z).mp t)
      exact ⟨.cons e j p,Nat.succ_le_succ w⟩
    rintro ⟨p,w⟩
    cases p with
    | nil => exact .inl rfl
    | @cons x z y e i p =>
      exact .inr ⟨z,⟨e,i⟩,(ih z).mpr (Chain.distance_le_iff.mpr ⟨p,Nat.le_of_succ_le_succ w⟩)⟩

end LocalReach

end
end Xu
