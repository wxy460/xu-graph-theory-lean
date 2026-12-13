import XuGraph.Chapter07.FruchtNeighbors

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [Group Γ] {s : ℕ} {f : Fin s → Γ} {x y z : Γ} {i k : Fin s} {b c : Bool} {j d : ℕ}

open Point Edge

abbrev Aut (f : Fin s → Γ) := (graph f).pointGroup

def level : Point Γ s → ℕ
  | site _ => 0
  | arm _ _ _ j _ => j+1

theorem map_dense (p : Aut f) {u : Point Γ s} (a : Dense f u) : Dense f (p.val u) := by
  obtain ⟨v,h,m⟩ := a
  exact ⟨p.val ∘ v,p.val.injective.comp h,fun i => (p.property _ _).mp (m i)⟩

theorem site_image (n : 2 ≤ s) (p : Aut f) (x : Γ) :
    ∃ y, p.val (site x) = site y := by
  have a := map_dense p (dense_site n f x)
  cases t : p.val (site x) with
  | site y => exact ⟨y,rfl⟩
  | arm y k c d l => rw [t] at a;exact False.elim (sparse_arm a)

omit [Group Γ] in
theorem level_zero {v : Point Γ s} : level v = 0 ↔ ∃ x, v = site x := by
  cases v <;> simp [level]

theorem step_bound {u v : Point Γ s} (a : (graph f).Adj u v) : level v ≤ level u + 1 := by
  obtain ⟨e,t⟩ := a
  change ends f e = s(u,v) at t
  cases e <;> simp [ends,center] at t <;>
    rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [level]

theorem level_upper (n : 2 ≤ s) (p : Aut f) (u : Point Γ s) :
    level (p.val u) ≤ level u := by
  have q (x : Γ) : level (p.val (site x)) = 0 := level_zero.mpr (site_image n p x)
  cases u with
  | site x => exact (q x).le
  | arm x i b d h =>
    induction d with
    | zero =>
      have l := step_bound ((p.property _ _).mp
        (show (graph f).Adj (site (tip f x i b)) (center x i b) from ⟨spoke x i b,rfl⟩))
      rw [q] at l
      exact l
    | succ d ih =>
      have l := step_bound ((p.property _ _).mp
        (show (graph f).Adj (arm x i b d (by omega)) (arm x i b (d+1) h)
          from ⟨stick x i b d h,rfl⟩))
      exact l.trans (Nat.add_le_add_right (ih (by omega)) 1)

theorem level_eq (n : 2 ≤ s) (p : Aut f) (u : Point Γ s) :
    level (p.val u) = level u := by
  have q := level_upper n p⁻¹ (p.val u)
  change level (p.val.symm (p.val u)) ≤ _ at q
  rw [p.val.symm_apply_apply] at q
  exact le_antisymm (level_upper n p u) q

theorem center_image (n : 2 ≤ s) (p : Aut f) (x : Γ) (i : Fin s) (b : Bool) :
    ∃ y k c, p.val (center x i b) = center y k c := by
  have h : level (p.val (center x i b)) = 1 := level_eq n p _
  cases t : p.val (center x i b) with
  | site y => rw [t] at h;cases h
  | arm y k c d l =>
    rw [t] at h
    have v : d = 0 := Nat.succ.inj h
    subst d
    exact ⟨y,k,c,rfl⟩

theorem forward {h : j ≤ len i b} {v : Point Γ s} (u : (graph f).Adj (arm x i b j h) v)
    (t : level v = j+2) :
    ∃ q : j+1 ≤ len i b, v = arm x i b (j+1) q := by
  cases v with
  | site y => cases t
  | arm y k c d l =>
    have w : d = j+1 := Nat.succ.inj t
    subst d
    obtain ⟨rfl,rfl,a⟩ := arm_arm.mp u
    have e : b = c := by grind
    subst c
    exact ⟨l,rfl⟩

theorem arm_image (n : 2 ≤ s) (p : Aut f)
    (m : p.val (center x i b) = center y k c) (h : j ≤ len i b) :
    ∃ q : j ≤ len k c, p.val (arm x i b j h) = arm y k c j q := by
  induction j with
  | zero => exact ⟨Nat.zero_le _,m⟩
  | succ j ih =>
    obtain ⟨l,d⟩ := ih (by omega)
    have a := (p.property _ _).mp
      (show (graph f).Adj (arm x i b j (by omega)) (arm x i b (j+1) h)
        from ⟨stick x i b j h,rfl⟩)
    rw [d] at a
    exact forward a (level_eq n p _)

theorem length_preserved (n : 2 ≤ s) (p : Aut f)
    (m : p.val (center x i b) = center y k c) : len i b = len k c := by
  have w : (p⁻¹ : Aut f).val (center y k c) = center x i b := p.val.symm_apply_eq.mpr m.symm
  exact le_antisymm (arm_image n p m le_rfl).choose (arm_image n p⁻¹ w le_rfl).choose

theorem decode (h : len i b = len k c) : i = k ∧ b = c := by
  cases b <;> cases c <;> simp [len] at h ⊢ <;> omega

theorem marked_image (n : 2 ≤ s) (p : Aut f) (x : Γ) (i : Fin s) (b : Bool) :
    ∃ y, p.val (center x i b) = center y i b := by
  obtain ⟨y,k,c,e⟩ := center_image n p x i b
  obtain ⟨rfl,rfl⟩ := decode (length_preserved n p e)
  exact ⟨y,e⟩

end Frucht

end Cayley

end
end Xu
