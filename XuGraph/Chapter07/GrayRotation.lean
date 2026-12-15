import XuGraph.Chapter07.GrayCenters

namespace Xu
open Finset
open scoped Classical
noncomputable section
namespace Flags.Cubic
variable {V W A B E : Type} {G : UGraph V E} {R : V → W → Prop} {F : V → V → Prop}
  {x y z u v : V} {a b : W} {i j k m n : ℕ}
open Subgroup
variable {K : Type} [Group K] {a₁ a₂ c : K}

theorem rotates_three {x y z : K} (σ : MulAut K)
    (a : σ x = y) (b : σ y = z) (d : σ z = x)
    (m : x ∈ center K) (n : y ∈ center K) (r : z ∈ center K)
    (f : x*y*z ≠ 1) (i : Nat.card (center K) ≤ 4) [Finite K] :
    x = y ∧ y = z := by
  by_cases u : x = y
  · exact ⟨u,a.symm.trans ((congrArg σ u).trans b)⟩
  have v : y ≠ z := fun t => u (σ.injective (a.trans (t.trans b.symm)))
  have w : z ≠ x := fun t => v (σ.injective (b.trans (t.trans d.symm)))
  have k : x ≠ 1 := fun t => u (t.trans (by rw [← a,t,map_one]))
  have l : y ≠ 1 := fun t => v (t.trans (by rw [← b,t,map_one]))
  have o : z ≠ 1 := fun t => w (t.trans (by rw [← d,t,map_one]))
  have h : σ (x*y*z) = x*y*z := by rw [map_mul,map_mul,a,b,d,mem_center_iff.mp m,mul_assoc]
  have no (g g' : K) (p : g ≠ g') (q : σ g = g') : g ≠ x*y*z :=
    fun t => p (t.trans (h.symm.trans ((congrArg σ t).symm.trans q)))
  have i1 := no _ _ u a
  have i2 := no _ _ v b
  have i3 := no _ _ w d
  letI := Fintype.ofFinite K
  let S : Finset K := {x,y,z,1,x*y*z}
  have A : S ⊆ ({g | g ∈ center K} : Finset K) := by
    simp [S,insert_subset_iff,m,n,r,mul_mem (mul_mem m n) r]
  have h1 := card_le_card A
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at i
  have h2 : S.card = 5 := by simp [S,u,v,w.symm,k,l,o,i1,i2,i3,f.symm]
  omega

theorem Spins.same [Finite K] (w : Spins a₁ a₂) (s : Nat.card K ∣ 16)
    (n : a₁*a₂ ≠ a₂*a₁) :
    ∃ c, c ∈ center K ∧ c*c = 1 ∧ a₁^2 = c ∧ a₂^2 = c ∧ a₁*a₂ = c*(a₂*a₁) := by
  obtain ⟨σ,m,t⟩ := w.cycle
  have u : σ (a₁^2) = (a₁⁻¹*a₂)^2 := by rw [map_pow,m]
  have v : σ ((a₁⁻¹*a₂)^2) = (a₂⁻¹)^2 := by
    rw [map_pow,map_mul,map_inv,m,t,mul_inv_rev,inv_inv,mul_inv_cancel_right]
  have e : σ ((a₂⁻¹)^2) = a₁^2 := by rw [map_pow,map_inv,t,inv_inv]
  have j := w.square s n
  have k := map_central σ j
  rw [u] at k
  have l := map_central σ k
  rw [v] at l
  let c := a₁^2*(a₁⁻¹*a₂)^2*(a₂⁻¹)^2
  have z : a₁*a₂ = c*(a₂*a₁) := by unfold c;rw [pow_two (a₁⁻¹*a₂)];group
  have f : c ≠ 1 := fun i => n (by simpa [i] using z)
  have r : c ∈ center K := mul_mem (mul_mem j k) l
  have sq : c^2 = 1 := by
    apply mul_right_cancel (b := a₂*a₁^2)
    rw [← central_power r z,one_mul,mem_center_iff.mp j]
  obtain ⟨i,b⟩ := rotates_three σ u v e j k l f (center_le_four s n)
  have r1 : c = (a₁^2)^3 := by unfold c;rw [← b,← i,pow_succ (a₁^2),pow_two (a₁^2)]
  have h1 : (a₁^2)^4 = 1 := by
    have d := power_sizes ((card_subgroup_dvd_card (center K)).trans s)
    have z1 := center_le_four s n
    have div : Nat.card (center K) ∣ 4 := by
      rcases d with d|d|d|d|d <;> rw [d] <;> first | decide | omega
    have d1 : (⟨_,j⟩ : center K)^4 = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((_root_.orderOf_dvd_natCard _).trans div)
    exact congrArg Subtype.val d1
  have h2 : (a₁^2)^2 = 1 := by
    rw [r1,← pow_mul,show 3*2=4+2 by decide,pow_add,h1,one_mul] at sq
    exact sq
  have h3 : a₁^2 = c := by rw [r1,pow_succ (a₁^2) 2,h2,one_mul]
  have h4 : a₂^2 = c := by
    have m1 := b.symm.trans (i.symm.trans h3)
    rw [inv_pow] at m1
    exact (inv_eq_iff_eq_inv.mp m1).trans (mul_eq_one_iff_eq_inv.mp (by rw [← pow_two,sq] : c*c=1)).symm
  exact ⟨c,r,by rw [← pow_two,sq],h3,h4,z⟩

end Flags.Cubic

end
end Xu
