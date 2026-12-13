import XuGraph.Chapter07.SwapJoint

namespace Xu
open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

namespace Cayley
namespace Swaps
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
  {S T : Finset (Perm V)} {x y z : V} {g h : Perm V} {n : ℕ}

variable {ι : Type*} [Fintype ι] [Fintype V]
  {u v : ι → Perm V} {A : Finset ι} {i j : ι}

def incident (u : ι → Perm V) (x : V) := univ.filter fun t => u t x ≠ x

omit [Fintype V] in
theorem incident_iff : i ∈ incident u x ↔ u i x ≠ x := by simp [incident]

def common (u : ι → Perm V) (A : Finset ι) :=
  univ.filter fun x => A ⊆ incident u x

theorem common_iff : x ∈ common u A ↔ ∀ i ∈ A, u i x ≠ x := by
  simp [common,subset_iff,incident_iff]

theorem common_one (a : ∀ i, (u i).IsSwap) (i : ι) : #(common u {i}) = 2 := by
  have c : common u {i} = (u i).support := by
    ext x
    simp [common_iff]
  rw [c]
  exact card_support_eq_two.mpr (a i)

theorem common_le (a : ∀ i, (u i).IsSwap) (b : Function.Injective u)
    (hi : i ∈ A) (hj : j ∈ A) (d : i ≠ j) : #(common u A) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  rw [common_iff] at hx hy
  exact double (a i) (a j) (b.ne d) (hx i hi) (hx j hj) (hy i hi) (hy j hj)

theorem common_triples (a : ∀ i, (u i).IsSwap) (b : Function.Injective u)
    (hi : i ∈ A) (hj : j ∈ A) (d : i ≠ j) :
    0 < #(common u A) ↔ ∀ k ∈ A, Joint (u i) (u j) (u k) := by
  rw [card_pos]
  constructor
  · rintro ⟨x,t⟩ k hk
    rw [common_iff] at t
    exact ⟨x,t _ hi,t _ hj,t _ hk⟩
  intro t
  obtain ⟨x,p,q,_⟩ := t _ hi
  refine ⟨x,common_iff.mpr fun k hk => ?_⟩
  obtain ⟨y,s,l,r⟩ := t k hk
  rwa [double (a _) (a _) (b.ne d) p q s l]

theorem common_size (a : ∀ i, (u i).IsSwap) (b : Function.Injective u)
    (c : ∀ i, (v i).IsSwap) (f : Function.Injective v)
    (t : ∀ i j k, i ≠ j → (Joint (u i) (u j) (u k) ↔ Joint (v i) (v j) (v k)))
    (A : Finset ι) : #(common u A) = #(common v A) := by
  by_cases e : A = ∅
  · simp [e,common]
  by_cases h : #A = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [common_one a,common_one c]
  have p := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (show 1 < #A by omega)
  have r : 0 < #(common u A) ↔ 0 < #(common v A) := by
    rw [common_triples a b hi hj d, common_triples c f hi hj d]
    exact forall_congr' fun k => forall_congr' fun _ => t i j k d
  have s := common_le a b hi hj d
  have l := common_le c f hi hj d
  omega

end Swaps

end Cayley

end
end Xu
