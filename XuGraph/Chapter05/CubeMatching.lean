import XuGraph.Chapter05.Factors
import XuGraph.Chapter04.CubePaths

namespace Xu

theorem UGraph.perfect_of_involution {V E : Type*} {G : UGraph V E} (g : G.Simple)
    (f : V → V) (i : Function.Involutive f) (a : ∀ x, G.Adj x (f x)) :
    G.PerfectMatching {e | ∃ x, G.ends e = s(x,f x)} := by
  apply (perfect_at g.1).mpr
  intro x
  obtain ⟨e,h⟩ := a x
  refine ⟨e,⟨⟨_,h⟩,by simp [Inc,h]⟩,?_⟩
  rintro d ⟨⟨y,k⟩,t⟩
  apply g.2
  rw [Inc,k,Sym2.mem_iff] at t
  rcases t with rfl|rfl
  · rw [h,k]
  rw [h,k,i y,Sym2.eq_swap]

namespace CubeRoutes
variable {n : ℕ}

theorem flip_matching (i : Fin n) :
    (graph n).PerfectMatching {e | ∃ x, (graph n).ends e = s(x,flip i x)} := by
  refine UGraph.perfect_of_involution (UGraph.asGraph_simple _) _ ?_ (toggle i)
  intro v
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem perfect_iff : (∃ M, (graph n).PerfectMatching M) ↔ 0 < n := by
  refine ⟨?_,fun h => ⟨_,flip_matching ⟨0,h⟩⟩⟩
  rintro ⟨M,m⟩
  obtain ⟨i,h⟩ := m.even
  rw [Nat.card_eq_fintype_card,cube_order] at h
  by_contra! a
  rw [show n = 0 by omega,pow_zero] at h
  omega

end CubeRoutes
end Xu
