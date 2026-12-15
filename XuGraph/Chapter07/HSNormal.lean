import XuGraph.Chapter07.HSParameters

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {K : Team} {x y z : V} {p g : Perm V}

def Stable (K : Team) := ∀ p ∈ simple, ∀ g ∈ K, p * g * p⁻¹ ∈ K

theorem back_in (h : y ∈ orbit K x) : x ∈ orbit K y := by
  obtain ⟨p,a,rfl⟩ := member.mp h
  exact member.mpr ⟨p⁻¹,K.inv_mem a,p.symm_apply_apply _⟩

theorem transport (a : Stable K) (u : p ∈ simple) (h : y ∈ orbit K x) :
    p y ∈ orbit K (p x) := by
  obtain ⟨g,k,rfl⟩ := member.mp h
  exact member.mpr ⟨_,a p u g k,by simp⟩

theorem same (a : Stable K) (u : p ∈ simple) : p y ∈ orbit K (p x) ↔ y ∈ orbit K x :=
  ⟨fun h => by simpa using transport a (simple.inv_mem u) h,transport a u⟩

theorem pair_type (a : Stable K) (n : x ≠ y) :
    y ∈ orbit K x ↔ if graph.Adj x y then (1 : V) ∈ orbit K 0 else (23 : V) ∈ orbit K 0 := by
  obtain ⟨p,h,e,d⟩ := pair x y n
  rw [← same a h,(relGroup_mem.mp (sub h)) x y,e]
  rcases d with f|f
  · rw [f,if_pos adj01]
  rw [f,if_neg not023]

theorem spread (a : Stable K) (n : K ≠ ⊥) :
    (1 : V) ∈ orbit K 0 ∧ (23 : V) ∈ orbit K 0 := by
  have hn : ∃ x y, x ≠ y ∧ y ∈ orbit K x := by
    by_contra! e
    apply n
    apply eq_bot_iff.mpr
    intro p g
    rw [Subgroup.mem_bot]
    ext x : 1
    by_contra b
    exact e x (p x) (Ne.symm b) (member.mpr ⟨p,g,rfl⟩)
  have f : (1 : V) ∈ orbit K 0 → (23 : V) ∈ orbit K 0 := by
    intro j
    have k : (2 : V) ∈ orbit K 0 := by
      rw [pair_type a (by decide),if_pos ((first_row _).mpr (by decide))]
      exact j
    have t := extend (back_in j) k
    rw [pair_type a (by decide),if_neg (by rw [link];decide)] at t
    exact t
  have g : (23 : V) ∈ orbit K 0 → (1 : V) ∈ orbit K 0 := by
    intro j
    have k : (72 : V) ∈ orbit K 0 := by
      rw [pair_type a (by decide),if_neg (by rw [link];decide)]
      exact j
    have t := extend (back_in j) k
    rw [pair_type a (by decide),if_pos (by rw [link];decide)] at t
    exact t
  obtain ⟨x,y,u,b⟩ := hn
  rw [pair_type a u] at b
  split at b
  · exact ⟨b,f b⟩
  exact ⟨g b,b⟩

theorem transitive (a : Stable K) (n : K ≠ ⊥) : orbit K 0 = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases e : 0 = x
  · exact e ▸ here _ _
  rw [pair_type a e]
  split
  · exact (spread a n).1
  exact (spread a n).2

end HigmanSims

end
end Xu
