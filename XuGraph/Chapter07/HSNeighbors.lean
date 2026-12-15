import XuGraph.Chapter07.HSFree

namespace Xu
open Finset Equiv
open scoped Classical
noncomputable section

namespace HigmanSims

variable {K : Team} {p g : Perm V} {v w : V}

def marks : ℕ := 8388606

theorem separate : ∀ x y : V, linked 0 x = false →
    rows x &&& marks = rows y &&& marks → x = y := by decide +kernel

theorem faithful (a : p ∈ group) (h : ∀ x ∈ neighbors 0, p x = x) : p = 1 := by
  have m : holds p marks := by
    intro x hx
    exact h x ((by decide +kernel : ∀ z : V, marks.testBit z.val = true → z ∈ neighbors 0) x hx)
  ext x : 1
  cases e : linked 0 x with
  | false => exact (separate x (p x) e (agree a (by decide) m x)).symm
  | true => exact h x (mem_filter.mpr ⟨mem_univ _,e⟩)

theorem conjugate (a : Stable K) (t : p ∈ simple) (u : p 0 = 0)
    (h : g ∈ anchors K [0]) : p*g*p⁻¹ ∈ anchors K [0] := by
  refine ⟨a p t g h.1,?_⟩
  intro x j
  simp at j
  subst x
  have b : p⁻¹ 0 = 0 := Perm.inv_eq_iff_eq.mpr u.symm
  rw [Perm.mul_apply,Perm.mul_apply,b,h.2 _ (by simp),u]

theorem central_move (a : Stable K) (p0 : p ∈ anchors simple [1,0])
    (h : v ∈ orbit (anchors K [0]) 1) : p v ∈ orbit (anchors K [0]) 1 := by
  obtain ⟨g,b,rfl⟩ := member.mp h
  refine member.mpr ⟨_,conjugate a p0.1 (p0.2 0 (by simp)) b,?_⟩
  have c : p⁻¹ 1 = 1 := Perm.inv_eq_iff_eq.mpr (p0.2 _ (by simp)).symm
  rw [Perm.mul_apply,Perm.mul_apply,c]

theorem moved_one (a : Stable K) (s : K ≤ simple) (n : K ≠ ⊥) :
    ∃ v ∈ orbit (anchors K [0]) 1, v ≠ 1 := by
  have h := fixes a n
  unfold Free at h
  push Not at h
  obtain ⟨g,j,e,k⟩ := h
  have r : ∃ x ∈ neighbors 0, g x ≠ x := by
    by_contra! w
    exact k (faithful (sub (s j)) w)
  obtain ⟨x,l,d⟩ := r
  rw [← rank_near] at l
  obtain ⟨p,m,rfl⟩ := member.mp l
  have u : p⁻¹ 0 = 0 := Perm.inv_eq_iff_eq.mpr (m.2 _ (by simp)).symm
  have b : g ∈ anchors K [0] := by simp [anchor,j,e]
  have c := conjugate a (simple.inv_mem m.1) u b
  refine ⟨_,member.mpr ⟨_,c,rfl⟩,?_⟩
  rw [inv_inv,Perm.mul_apply,Perm.mul_apply,ne_eq,Perm.inv_eq_iff_eq]
  exact d

theorem full_local (a : Stable K) (s : K ≤ simple) (n : K ≠ ⊥) :
    orbit (anchors K [0]) 1 = neighbors 0 := by
  obtain ⟨v,b,c⟩ := moved_one a s n
  have t := first_sub (s.trans sub)
  have q : v ∈ orbit (anchors simple [1,0]) 2 := rank_other.symm ▸ mem_erase.mpr ⟨c,t b⟩
  obtain ⟨p,m,rfl⟩ := member.mp q
  have f : (2 : V) ∈ orbit (anchors K [0]) 1 := by
    simpa using central_move a ((anchors simple [1,0]).inv_mem m) b
  apply Subset.antisymm t
  intro w j
  by_cases r : w = 1
  · subst w
    exact here _ _
  have l := mem_erase.mpr ⟨r,j⟩
  rw [← rank_other] at l
  obtain ⟨g,h,rfl⟩ := member.mp l
  exact central_move a h f

theorem multiple_eleven (a : Stable K) (s : K ≤ simple) (n : K ≠ ⊥) :
    11 ∣ Nat.card K := by
  have e := step K [] 0
  rw [base] at e
  have l := step K [0] 1
  rw [full_local a s n,near_size] at l
  rw [← e,← l]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by decide) _) _

end HigmanSims

end
end Xu
