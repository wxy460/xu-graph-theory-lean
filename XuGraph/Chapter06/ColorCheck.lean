import XuGraph.Chapter06.CriticalComplete
import XuGraph.Chapter01.GirthFive
import XuGraph.Chapter01.MooreExamples

namespace Xu
open UGraph
variable {V E : Type*} {G : UGraph V E} {k : ℕ}

def UGraph.NoTriangle (G : UGraph V E) := ∀ x y z, G.Adj x y → G.Adj x z → ¬G.Adj y z

theorem DGraph.color_edges {D : DGraph V E} (f : V → Fin k) :
    D.underlying.Proper k f ↔ ∀ e, f (D.tail e) ≠ f (D.head e) := by
  refine ⟨fun h e => h _ _ ⟨e,rfl⟩,?_⟩
  rintro h x y ⟨e,r⟩
  rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h e
  exact (h e).symm

theorem DGraph.omit_color {D : DGraph V E} (e : E) (f : V → Fin k)
    (p : ∀ a, a ≠ e → f (D.tail a) ≠ f (D.head a)) :
    D.underlying.ColorsEdges k {e}ᶜ := by
  refine ⟨f,?_⟩
  intro a i x y r
  rcases Sym2.eq_iff.mp r with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p a i
  exact (p a i).symm

namespace ColorCheck
variable [DecidableEq V] (N : V → List V)

def search (k : ℕ) : List V → List (V × Fin k) → Bool
  | [],_ => true
  | x::xs,L => (List.finRange k).any fun i =>
    (L.all fun a => !(N x).contains a.1 || i != a.2) && search k xs ((x,i)::L)

theorem search_accepts (valid : ∀ x y, y ∈ N x → G.Adj x y)
    {c : V → Fin k} (p : G.Proper k c) (xs : List V) (L : List (V × Fin k))
    (m : ∀ a ∈ L, c a.1 = a.2) : search N k xs L = true := by
  induction xs generalizing L with
  | nil => rfl
  | cons x xs ih =>
    rw [search,List.any_eq_true]
    refine ⟨c x,by simp, Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,ih _ ?_⟩⟩
    · intro a i
      by_cases e : a.1 ∈ N x
      · have t := p x _ (valid x _ e)
        rw [m _ i] at t
        simp [t]
      simp [e]
    rintro a (h : a ∈ (x,c x)::L)
    rcases List.mem_cons.mp h with rfl|u
    · rfl
    exact m _ u

theorem reject (valid : ∀ x y, y ∈ N x → G.Adj x y)
    (xs : List V) (m : search N k xs [] = false) : ¬G.Colorable k := by
  rintro ⟨c,p⟩
  have q := search_accepts N valid p xs [] (by simp)
  rw [m] at q
  contradiction

omit [DecidableEq V] in
theorem triangle_free (valid : ∀ x y, y ∈ N x ↔ G.Adj x y)
    (m : ∀ x y z, y ∈ N x → z ∈ N x → z ∉ N y) : G.NoTriangle := by
  simp_rw [valid] at m
  exact m

end ColorCheck
end Xu
