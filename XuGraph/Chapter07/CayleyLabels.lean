import XuGraph.Chapter07.CayleySylow

namespace Xu
open Subgroup MulAction
open scoped Classical
noncomputable section

namespace Cayley.Small
universe u v
variable {V : Type u} {G : Type v} [Group G] {p d : ℕ} {R : V → V → Prop}

theorem label_model {A : Type u} [Group A] (f : A → V) (a : Function.Bijective f)
    (i : ∀ g h, R (f g) (f h) ↔ R (f 1) (f (g⁻¹ * h)))
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  let b := Equiv.ofBijective f a
  have ne : ∃ g, R (f 1) (f g) := by
    obtain ⟨x,y,t⟩ := e
    obtain ⟨g,rfl⟩ := a.2 x
    obtain ⟨h,rfl⟩ := a.2 y
    exact ⟨_,(i g h).mp t⟩
  refine ⟨A,_,⟨⟨⟨{g | R (f 1) (f g)},ne,l _⟩,b.symm,fun x y => ?_⟩⟩⟩
  change R x y ↔ R (f 1) (f ((b.symm x)⁻¹ * b.symm y))
  rw [← i]
  change R x y ↔ R (b (b.symm x)) (b (b.symm y))
  simp

theorem quotient_model {A : Type u} [Group A] (f : A → V)
    (N : Subgroup A) [N.Normal] (s : Function.Surjective f)
    (a : ∀ g h, f g = f h ↔ g⁻¹ * h ∈ N)
    (b : ∀ g h, R (f g) (f h) ↔ R (f 1) (f (g⁻¹ * h)))
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R := by
  let q := QuotientGroup.mk' N
  let t : A ⧸ N → V := fun g => f g.out
  have key (g h) : f g = f h ↔ q g = q h := (a g h).trans QuotientGroup.eq.symm
  have lift (g) : t (q g) = f g := (key _ _).mpr (QuotientGroup.out_eq' (q g))
  refine label_model t ⟨?_,?_⟩ ?_ l e
  · intro g h
    obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N g
    obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N h
    change t (q u) = t (q v) → _
    rw [lift,lift,key]
    exact id
  · intro x
    obtain ⟨g,rfl⟩ := s x
    exact ⟨_,lift g⟩
  intro g h
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective N g
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective N h
  change R (t (q u)) (t (q v)) ↔ R (t 1) (t ((q u)⁻¹ * (q v)))
  rw [← map_inv,← map_mul,← map_one q,lift,lift,lift,lift]
  exact b u v

theorem same_image [MulAction G V] (x : V) (g h : G) :
    g • x = h • x ↔ g⁻¹ * h ∈ stabilizer G x := by
  rw [mem_stabilizer_iff,mul_smul,inv_smul_eq_iff,eq_comm]

theorem shift [MulAction G V] (a : Invariant G R) (x : V) (g h : G) :
    R (g • x) (h • x) ↔ R x ((g⁻¹*h) • x) := by
  simpa only [inv_smul_smul,mul_smul] using a g⁻¹ (g • x) (h • x)

theorem normal_model {A : Type u} [Group A] [MulAction A V] {x : V}
    (t : Full A x) (n : (stabilizer A x).Normal) (a : Invariant A R)
    (l : ∀ x, ¬R x x) (e : ∃ x y, R x y) : HasModel R :=
  quotient_model (fun g : A => g • x) (stabilizer A x) t (same_image x)
    (fun g h => by dsimp only;rw [one_smul];exact shift a x g h) l e

end Cayley.Small

end
end Xu
