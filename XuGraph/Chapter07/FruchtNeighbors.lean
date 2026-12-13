import XuGraph.Chapter07.FruchtGraph

namespace Xu
open Finset
open scoped Classical
noncomputable section

namespace Cayley
namespace Frucht
variable {Γ : Type*} [Group Γ] {s : ℕ} {f : Fin s → Γ} {x y z : Γ} {i k : Fin s} {b c : Bool} {j d : ℕ}

open Point Edge

theorem site_site : ¬(graph f).Adj (site x) (site y) := by
  rintro ⟨e,h⟩
  change ends f e = _ at h
  cases e <;> simp [ends,center] at h

theorem site_arm {h : j ≤ len i b} :
    (graph f).Adj (site y) (arm x i b j h) ↔ j = 0 ∧ y = tip f x i b := by
  constructor
  · rintro ⟨e,t⟩
    change ends f e = _ at t
    cases e <;> simp [ends,center] at t
    grind
  rintro ⟨rfl,rfl⟩
  exact ⟨spoke _ _ _,rfl⟩

theorem arm_site {h : j ≤ len i b} :
    (graph f).Adj (arm x i b j h) (site y) ↔ j = 0 ∧ y = tip f x i b := by
  rw [UGraph.Adj,Sym2.eq_swap]
  exact site_arm

theorem arm_arm {h : j ≤ len i b} {l : d ≤ len k c} :
    (graph f).Adj (arm x i b j h) (arm y k c d l) ↔
    x = y ∧ i = k ∧ ((b ≠ c ∧ j = 0 ∧ d = 0) ∨ (b = c ∧ (j+1 = d ∨ d+1 = j))) := by
  constructor
  · rintro ⟨e,t⟩
    change ends f e = _ at t
    cases e <;> simp [ends,center] at t <;> grind
  rintro ⟨rfl,rfl,⟨t,rfl,rfl⟩|⟨rfl,rfl|rfl⟩⟩
  · refine ⟨bridge x i,?_⟩
    cases b <;> cases c <;> simp [graph,ends,center] at *
  · exact ⟨stick x i b j l,rfl⟩
  exact ⟨stick x i b d h,Sym2.eq_swap⟩

def siteOf (f : Fin s → Γ) (x : Γ) (i : Fin s) (b : Bool) := if b then x * (f i)⁻¹ else x

def contact (f : Fin s → Γ) (x : Γ) (w : Fin s × Bool) : Point Γ s :=
  center (siteOf f x w.1 w.2) w.1 w.2

theorem connected_contact (f : Fin s → Γ) (x : Γ) (w : Fin s × Bool) :
    (graph f).Adj (site x) (contact f x w) := by
  rw [contact,site_arm]
  cases w with | mk i b => cases b <;> simp [tip,siteOf]

theorem diff_contact (f : Fin s → Γ) (x : Γ) : Function.Injective (contact f x) := by
  intro v w h
  simp only [contact,center,Point.arm.injEq] at h
  exact Prod.ext h.2.1 h.2.2.1

def Dense (f : Fin s → Γ) (u : Point Γ s) : Prop :=
  ∃ v : Fin 4 → Point Γ s, Function.Injective v ∧ ∀ i, (graph f).Adj u (v i)

theorem dense_site (n : 2 ≤ s) (f : Fin s → Γ) (x : Γ) : Dense f (site x) := by
  have m : Fintype.card (Fin 4) ≤ Fintype.card (Fin s × Bool) := by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool];omega
  let p := (Function.Embedding.nonempty_of_card_le m).some
  exact ⟨contact f x ∘ p,(diff_contact f x).comp p.injective,fun i => connected_contact _ _ _⟩

theorem sparse_arm {h : j ≤ len i b} : ¬Dense f (arm x i b j h) := by
  let parent := if j = 0 then site (tip f x i b) else arm x i b (j-1) (by omega)
  let child := arm x i b (min (j+1) (len i b)) (min_le_right _ _)
  let group := ({parent,child,center x i (!b)} : Finset (Point Γ s))
  have subset : ∀ v, (graph f).Adj (arm x i b j h) v → v ∈ group := by
    rintro (y|⟨y,k,c,d,l⟩) r
    · obtain ⟨t,rfl⟩ := arm_site.mp r
      exact mem_insert.mpr (.inl (by simp [parent,t]))
    obtain ⟨rfl,rfl,t⟩ := arm_arm.mp r
    rcases t with ⟨a,_,rfl⟩|⟨rfl,rfl|q⟩
    · have e : c = !b := by cases b <;> cases c <;> simp_all
      subst c
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_singleton_self _))))
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl (by simp [child,min_eq_left l]))))
    exact mem_insert.mpr (.inl (by simp [parent,show j ≠ 0 by omega,show j - 1 = d by omega]))
  rintro ⟨v,a,m⟩
  have q := card_le_card_of_injOn (s := (univ : Finset (Fin 4))) (t := group) v
    (fun k _ => subset _ (m k)) a.injOn
  rw [card_univ,Fintype.card_fin] at q
  have z := card_insert_le parent ({child,center x i (!b)} : Finset (Point Γ s))
  have r := card_insert_le child ({center x i (!b)} : Finset (Point Γ s))
  rw [card_singleton] at r
  unfold group at q
  omega

end Frucht

end Cayley

end
end Xu
