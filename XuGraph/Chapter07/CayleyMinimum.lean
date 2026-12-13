import XuGraph.Chapter07.CayleySixEntries
import XuGraph.Chapter07.CayleyPetersen

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

theorem transfer {A : Type v} [Group A] (f : A ≃ V)
    (i : ∀ g h, R (f g) (f h) ↔ R (f 1) (f (g⁻¹ * h)))
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  letI := f.symm.group
  let q : V ≃* A := f.symm.mulEquiv
  have j (x) : f (q x) = x := f.apply_symm_apply x
  refine label_model id Function.bijective_id (fun x y => ?_) l e
  have k := i (q x) (q y)
  rw [← map_inv,← map_mul,← map_one q,j,j,j,j] at k
  exact k

theorem six [Finite V] (t : PointTransitive R) (sz : Nat.card V = 6)
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  obtain ⟨f,a,h⟩ := Six.represent l t sz e.choose
  obtain ⟨u,v,w⟩ := Six.equal_counts h t
  obtain ⟨s,k,q⟩ := Six.classify a u v w
  letI := Six.groupLaw s
  apply transfer ((Six.skew k).trans f) _ l e
  intro x y
  exact (h _ _).symm.trans ((iff_of_eq (congrArg (· = true) (q x y))).trans (h _ _))

theorem below_ten [Finite V] (t : PointTransitive R) (sz : Nat.card V < 10)
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  have nd : Nontrivial V := by
    obtain ⟨x,y,h⟩ := e
    exact ⟨x,y,fun z => l y (z ▸ h)⟩
  letI := Fintype.ofFinite V
  have a : 1 < Nat.card V := by rw [Nat.card_eq_fintype_card];exact Fintype.one_lt_card
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
  generalize h : Nat.card V = k at sz a ⊢
  interval_cases k
  · exact prime_representation (p := 2) (d := 1) t h (by decide) l e
  · exact prime_representation (p := 3) (d := 1) t h (by decide) l e
  · exact prime_representation (p := 2) (d := 2) t h (by decide) l e
  · exact prime_representation (p := 5) (d := 1) t h (by decide) l e
  · exact six t h l e
  · exact prime_representation (p := 7) (d := 1) t h (by decide) l e
  · exact prime_representation (p := 2) (d := 3) t h (by decide) l e
  · exact prime_representation (p := 3) (d := 2) t h (by decide) l e

theorem minimum [Finite V] (t : PointTransitive R) (l : ∀ x, ¬R x x) (e : ∃ x y, R x y)
    (n : ¬HasModel R) : 10 ≤ Nat.card V ∧ petersen.order = 10 ∧ petersen.Simple ∧
    (∃ x y, petersen.Adj x y) ∧ petersen.VertexTransitive ∧ ¬HasModel petersen.Adj :=
  ⟨le_of_not_gt fun k => n (below_ten t k l e),by decide,Petersen.simple,
    ⟨(false,0),(false,1),(0,0),rfl⟩,Petersen.transitive_non_cayley⟩

theorem empty_counter :
    PointTransitive (fun _ _ : Unit => False) ∧ ¬HasModel (fun _ _ : Unit => False) := by
  refine ⟨fun x y => ⟨1,Subsingleton.elim _ _⟩,fun h => ?_⟩
  exact (needs_edge h).choose_spec.choose_spec

end Cayley.Small

end
end Xu
